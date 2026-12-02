#!/usr/bin/env python3
"""Compare the pure scalar implementation, pinned native Dalek and integer arithmetic."""

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import random
import re
import subprocess
import sys
import tarfile
import time
import tomllib

ROOT = Path(__file__).resolve().parents[2]
HERE = Path(__file__).resolve().parent
ORDER = 2**252 + 27742317777372353535851937790883648493
# Native compiler pinned by the assessed Agave 4.4.2 release.
TOOLCHAIN = "1.98.1"
RUSTFLAGS = ('--cfg curve25519_dalek_backend="serial" '
             '--cfg curve25519_dalek_bits="64" '
             '-C overflow-checks=off -C debug-assertions=off')
DALEK_REVISION = "5312a0311ec40df95be953eacfa8a11b9a34bc54"
REPLAY_SOURCE = HERE / "SolanalibTest/Conformance/ZkScalarsMain.lean"
REPLAY_EXE = "solanalib-zk-scalar-replay"
CAMPAIGN_VERSION = 1


def encode(value, width=32):
    """Encode an independent integer fixture in little-endian byte order."""
    return value.to_bytes(width, "little").hex()


def fixtures(random_cases):
    """Boundary inputs followed by reproducible nonuniform 256-bit values."""
    rng = random.Random(0x2022)
    values = [0, 1, 2, ORDER - 1, ORDER, ORDER + 1, 2**51 - 1, 2**51,
              2**52 - 1, 2**52, 2**252 - 1, 2**253 - 1, 2**255, 2**256 - 1,
              int.from_bytes(bytes(range(32)), "little"),
              int.from_bytes(bytes(reversed(range(32))), "little")]
    values += [rng.getrandbits(256) for _ in range(random_cases)]
    rows = []
    for index, left in enumerate(values):
        right = values[(index + 7) % len(values)]
        wide = left + (right << 256)
        expected = {
            "reduce": encode(left % ORDER),
            "canonical": encode(left) if left < ORDER else "none",
            "wide": encode(wide % ORDER),
            "add": encode((left + right) % ORDER),
            "sub": encode((left - right) % ORDER),
            "mul": encode((left * right) % ORDER),
            "neg": encode(-left % ORDER),
        }
        for operation, result in expected.items():
            argument = encode(wide, 64) if operation == "wide" else encode(left)
            rows.append((f"{operation}-{index}", operation, argument, encode(right), result))
    rows.append(("wide-all-bits", "wide", "ff" * 64, "00" * 32,
                 encode((2**512 - 1) % ORDER)))
    return rows


def boundary_values(bits):
    """Byte, 52-bit limb, machine-word and group-order boundaries, without wrapping."""
    maximum = 2**bits - 1
    values = {0, 1, 2, 3, maximum - 1, maximum}
    positions = set(range(0, bits + 1, 8)) | set(range(0, bits + 1, 52))
    positions |= {51, 52, 53, 103, 104, 105, 155, 156, 157, 207, 208, 209,
                  251, 252, 253, 254, 255, 256, 259, 260, 261, bits - 1, bits}
    for bit in sorted(positions):
        if 0 <= bit <= bits:
            values.update(2**bit + delta for delta in [-2, -1, 0, 1, 2]
                          if 0 <= 2**bit + delta <= maximum)
    for multiple in [0, 1, 2, 3, 7, 8, 15, 16, maximum // ORDER - 1, maximum // ORDER]:
        values.update(multiple * ORDER + delta for delta in [-2, -1, 0, 1, 2]
                      if 0 <= multiple * ORDER + delta <= maximum)
    values.update(int.from_bytes(bytes([byte]) * (bits // 8), "little")
                  for byte in [0x33, 0x55, 0x7f, 0x80, 0xaa, 0xcc])
    return sorted(values)


def sample_integer(rng, bits, profile):
    """Independent inputs, including low-density, dense and carry-triggering patterns."""
    maximum = 2**bits - 1
    if profile == 0:
        return rng.getrandbits(bits), "uniform"
    if profile in [1, 2]:
        sparse = sum(1 << bit for bit in rng.sample(range(bits), rng.randrange(1, 9)))
        return (sparse, "sparse") if profile == 1 else (maximum ^ sparse, "dense")
    if profile == 3:
        bit = rng.randrange(1, bits + 1)
        return (2**bit + rng.randrange(-2, 3)) & maximum, "power-boundary"
    if profile == 4:
        multiple = rng.randrange(maximum // ORDER + 1)
        return (multiple * ORDER + rng.randrange(-4, 5)) & maximum, "order-boundary"
    if profile == 5:
        data = bytearray(rng.choice([b"\x55\xaa", b"\x00\xff", b"\xff\x00"])
                         * (bits // 16))
        data[rng.randrange(len(data))] = rng.getrandbits(8)
        return int.from_bytes(data, "little"), "alternating-bytes"
    word = rng.randrange(1, (bits - 1) // 52 + 1)
    low = 2**(52 * word) + rng.randrange(-2, 3)
    high = rng.getrandbits(bits - 52 * word) << (52 * word)
    return (high + low) & maximum, "limb-carry"


def scalar_row(identity, operation, left, right=0):
    """The expected result uses integer arithmetic, never Rust or Lean observations."""
    arithmetic = operation.removeprefix("canonical-")
    if operation == "canonical":
        expected = encode(left) if left < ORDER else "none"
    elif operation.startswith("canonical-") and (
            left >= ORDER or (arithmetic != "neg" and right >= ORDER)):
        expected = "none"
    elif arithmetic in ["reduce", "wide", "u64"]:
        expected = encode(left % ORDER)
    elif arithmetic == "add":
        expected = encode((left + right) % ORDER)
    elif arithmetic == "sub":
        expected = encode((left - right) % ORDER)
    elif arithmetic == "mul":
        expected = encode(left * right % ORDER)
    elif arithmetic == "neg":
        expected = encode(-left % ORDER)
    else:
        raise ValueError(f"unknown scalar fixture operation: {operation}")
    width = 64 if operation == "wide" else 8 if operation == "u64" else 32
    return identity, operation, encode(left, width), encode(right), expected


def campaign_fixtures(case_count, seed):
    """An explicit boundary suite plus exactly case_count seeded independent input rows."""
    if case_count == 0:
        return [], {"version": CAMPAIGN_VERSION, "seed": seed, "random_cases": 0,
                    "boundary_cases": 0, "input_profiles": {}}
    rng = random.Random(seed)
    rows = []
    values = boundary_values(256)
    for index, left in enumerate(values):
        right = values[(index * 37 + 13) % len(values)]
        for operation in ["reduce", "canonical", "add", "sub", "mul", "neg"]:
            rows.append(scalar_row(f"boundary-{operation}-{index}", operation, left, right))
    for index, left in enumerate(boundary_values(512)):
        rows.append(scalar_row(f"boundary-wide-{index}", "wide", left))
    for index, left in enumerate(boundary_values(64)):
        rows.append(scalar_row(f"boundary-u64-{index}", "u64", left))
    canonical = sorted({value % ORDER for value in values})
    for index, left in enumerate(canonical):
        right = canonical[(index * 19 + 7) % len(canonical)]
        for operation in ["canonical-add", "canonical-sub", "canonical-mul", "canonical-neg"]:
            rows.append(scalar_row(f"boundary-{operation}-{index}", operation, left, right))
    boundary_count = len(rows)
    operations = ["reduce", "canonical", "wide", "add", "sub", "mul", "neg",
                  "canonical-add", "canonical-sub", "canonical-mul", "canonical-neg", "u64"]
    profiles = Counter()
    for index in range(case_count):
        operation = operations[index % len(operations)]
        profile = (index // len(operations)) % 7
        bits = 512 if operation == "wide" else 64 if operation == "u64" else 256
        left, name = sample_integer(rng, bits, profile)
        right, _ = sample_integer(rng, 256, (profile + 3) % 7)
        if operation == "canonical" or operation.startswith("canonical-"):
            mode = (index // (len(operations) * 7)) % 4
            if mode == 0:
                left, right = left % ORDER, right % ORDER
                name += ":canonical"
            elif mode == 1:
                left, right = rng.randrange(ORDER), rng.randrange(ORDER)
                name = "uniform-canonical"
            elif mode == 2:
                left = rng.randrange(ORDER, 2**256)
                right %= ORDER
                name += ":rejected-left"
            else:
                left %= ORDER
                right = rng.randrange(ORDER, 2**256)
                name += ":rejected-right" if operation not in ["canonical", "canonical-neg"] \
                    else ":canonical"
        rows.append(scalar_row(f"campaign-{index:08d}-{operation}-{name}",
                               operation, left, right))
        profiles[name] += 1
    return rows, {"version": CAMPAIGN_VERSION, "seed": seed, "random_cases": case_count,
                  "boundary_cases": boundary_count,
                  "input_profiles": dict(sorted(profiles.items()))}


def observations(text):
    """Parse exact observations, rejecting malformed and duplicate identities."""
    result = {}
    for line in text.splitlines():
        key, value = line.split("\t")
        if key in result:
            raise ValueError(f"duplicate observation: {key}")
        result[key] = value
    return result


def compare(name, actual, expected):
    """Require exact observation identities and values, for runs and negative controls."""
    missing = sorted(expected.keys() - actual.keys())
    unexpected = sorted(actual.keys() - expected.keys())
    wrong = sorted(key for key in actual.keys() & expected.keys() if actual[key] != expected[key])
    if missing or unexpected or wrong:
        raise ValueError(f"{name}: missing={missing[:8]}, unexpected={unexpected[:8]}, "
                         f"wrong={wrong[:8]}")


def reject_control(name, actual, expected):
    """Exercise the same comparator that accepts the real observations."""
    try:
        compare(name, actual, expected)
    except ValueError:
        return
    raise RuntimeError(f"comparison control accepted invalid observations: {name}")


def run(command, log, env=None, stdin=None):
    """Retain both process streams before reporting failure."""
    started = time.perf_counter()
    result = subprocess.run(command, cwd=ROOT, env=env, input=stdin,
                            capture_output=True, text=True)
    log.with_suffix(".stdout").write_text(result.stdout)
    log.with_suffix(".stderr").write_text(result.stderr)
    recorded = {"command": [str(argument) for argument in command],
                "returncode": result.returncode, "seconds": time.perf_counter() - started}
    if stdin is not None:
        recorded["stdin_sha256"] = hashlib.sha256(stdin.encode()).hexdigest()
    log.with_suffix(".command.json").write_text(json.dumps(recorded, indent=2) + "\n")
    if result.returncode:
        raise RuntimeError(f"command failed; see {log.with_suffix('.stderr')}")
    return result.stdout


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fixture_text(rows):
    """Serialize without changing old fixture bytes, rejecting accidental case collisions."""
    identities = [row[0] for row in rows]
    if len(set(identities)) != len(identities):
        raise ValueError("duplicate fixture identity")
    return "".join("\t".join(row) + "\n" for row in rows)


def specification_source(module):
    """Resolve a direct model through its registered source component."""
    if module == 'Solanalib.Specs.Curve25519Dalek' or module.startswith('Solanalib.Specs.Curve25519Dalek.'):
        source = ROOT / 'Math'
    elif module == 'Solanalib.Specs.SolanaZkSdk' or module.startswith('Solanalib.Specs.SolanaZkSdk.'):
        source = ROOT / 'Token2022Verification'
    else:
        source = ROOT / 'packages/solanalib-specs'
    return source / (module.replace('.', '/') + '.lean')


def module_relative_path(path):
    """Recover the stable Lean module name from any development source root."""
    roots = [ROOT / 'Math/Conformance', ROOT / 'Token2022Verification/Conformance',
             ROOT / 'Math', ROOT / 'Token2022Verification', ROOT / 'packages/solanalib-specs']
    for source in roots:
        if path.is_relative_to(source):
            return path.relative_to(source).with_suffix('')
    raise ValueError('Unregistered comparison source: ' + str(path))


def implementation_sources(replay_source):
    """Find the replay and every transitive concrete Specs source it imports."""
    seen = set()

    def visit(path):
        if path in seen:
            return
        seen.add(path)
        for module in re.findall(r"^(?:public )?import (Solanalib\.Specs\.[\w.]+)",
                                 path.read_text(), flags=re.MULTILINE):
            visit(specification_source(module))

    visit(replay_source)
    return sorted(seen)


def source_snapshot(paths):
    return {str(path.relative_to(ROOT)): digest(path) for path in sorted(set(paths))}


def compiled_snapshot(replay_source, executable):
    """Identify the compiled modules selected by the just-completed Lake build."""
    compiled = {str(executable.relative_to(ROOT)): digest(executable)}
    for path in implementation_sources(replay_source):
        module = module_relative_path(path)
        artifact = ROOT / ".lake/build/lib/lean" / module.with_suffix(".olean")
        compiled[str(artifact.relative_to(ROOT))] = digest(artifact)
        for suffix in [".c", ".c.o", ".c.o.export"]:
            artifact = ROOT / ".lake/build/ir" / module.with_suffix(suffix)
            if artifact.exists():
                compiled[str(artifact.relative_to(ROOT))] = digest(artifact)
    return compiled


def require_unchanged(label, original, current):
    if original != current:
        changed = sorted(key for key in original.keys() | current.keys()
                         if original.get(key) != current.get(key))
        raise RuntimeError(f"{label} changed during comparison: {changed[:8]}; "
                           "rerun on stable sources")


def native_sources(metadata, lock_path, evidence):
    """Authenticate the pinned registry archives and every unpacked source file in them."""
    lock = tomllib.loads(lock_path.read_text())
    result, tracked = {}, {}
    for name, version in [("curve25519-dalek", "4.1.3"), ("subtle", "2.6.1")]:
        packages = [package for package in metadata["packages"] if package["name"] == name]
        if len(packages) != 1 or packages[0]["version"] != version:
            raise RuntimeError(f"unexpected native package selection for {name}")
        package = packages[0]
        locked = next(package for package in lock["package"]
                      if package["name"] == name and package["version"] == version)
        if package["source"] != locked["source"] or not package["source"].startswith("registry+"):
            raise RuntimeError(f"{name} does not use its locked registry source")
        directory = Path(package["manifest_path"]).parent
        archive = directory.parents[2] / "cache" / directory.parent.name / f"{name}-{version}.crate"
        if digest(archive) != locked["checksum"]:
            raise RuntimeError(f"registry archive checksum mismatch: {name}")
        tracked[archive] = digest(archive)
        observed = {}
        with tarfile.open(archive) as crate:
            for member in crate.getmembers():
                if not member.isfile():
                    continue
                relative = Path(member.name).relative_to(f"{name}-{version}")
                actual = directory / relative
                expected = hashlib.sha256(crate.extractfile(member).read()).hexdigest()
                if digest(actual) != expected:
                    raise RuntimeError(f"unpacked registry source changed: {name}/{relative}")
                tracked[actual] = expected
                if relative.suffix == ".rs" or relative.name in ["Cargo.toml", "build.rs"]:
                    observed[str(relative)] = expected
        vcs = json.loads((directory / ".cargo_vcs_info.json").read_text())
        if name == "curve25519-dalek" and vcs["git"]["sha1"] != DALEK_REVISION:
            raise RuntimeError("unexpected curve25519-dalek source revision")
        node = next(node for node in metadata["resolve"]["nodes"] if node["id"] == package["id"])
        result[name] = {"version": version, "registry_source": package["source"],
                        "package_checksum": locked["checksum"], "vcs": vcs,
                        "features": sorted(node["features"]), "sources": observed}
    (evidence / "native-sources.json").write_text(json.dumps(result, indent=2) + "\n")
    return result, tracked


def comparison_controls(rows, observations_seen, binary, executable, evidence,
                        mutated_row, mutated_expected):
    """Check comparison rejection and that both executables are independent of expected data."""
    expected = {row[0]: row[4] for row in rows}
    controls = []
    damaged = dict(observations_seen)
    damaged[rows[0][0]] = "invalid"
    missing = dict(observations_seen)
    missing.pop(rows[0][0])
    unexpected = dict(observations_seen, unexpected_fixture="invalid")
    for label, invalid in [("changed-value", damaged), ("missing-observation", missing),
                           ("unexpected-observation", unexpected)]:
        reject_control(label, invalid, expected)
        controls.append({"name": label, "status": "rejected"})
    for label, text in [("duplicate-observation", "case\tvalue\ncase\tvalue\n"),
                        ("malformed-observation", "case\tvalue\textra\n")]:
        try:
            observations(text)
        except ValueError:
            controls.append({"name": label, "status": "rejected"})
        else:
            raise RuntimeError(f"observation parser accepted {label}")

    representatives = {}
    for row in rows:
        representatives.setdefault((row[1], row[4] == "none"), row)
    poisoned = fixture_text([(*row[:4], "ignored-expected-column")
                             for row in representatives.values()])
    poisoned_path = evidence / "poisoned-expected.tsv"
    poisoned_path.write_text(poisoned)
    selected_expected = {row[0]: row[4] for row in representatives.values()}
    native = observations(run([str(binary)], evidence / "native-poisoned", stdin=poisoned))
    lean = observations(run([str(executable), str(poisoned_path)], evidence / "lean-poisoned"))
    compare("Rust with poisoned expected column", native, selected_expected)
    compare("Lean with poisoned expected column", lean, selected_expected)
    controls.append({"name": "expected-column-independence", "status": "passed",
                     "cases": len(selected_expected), "implementations": ["Rust", "Lean"]})

    mutated = fixture_text([mutated_row])
    mutated_path = evidence / "mutated-input.tsv"
    mutated_path.write_text(mutated)
    stale = {mutated_row[0]: mutated_row[4]}
    fresh = {mutated_row[0]: mutated_expected}
    for name, observed in [
        ("Rust", observations(run([str(binary)], evidence / "native-mutated", stdin=mutated))),
        ("Lean", observations(run([str(executable), str(mutated_path)], evidence / "lean-mutated")))
    ]:
        compare(f"{name} changed input", observed, fresh)
        reject_control(f"{name} stale expected value after changed input", observed, stale)
        controls.append({"name": f"{name.lower()}-changed-input", "status": "rejected"})
    (evidence / "controls.json").write_text(json.dumps(controls, indent=2) + "\n")
    return controls


def execute_comparison(evidence, rows, source_paths, replay_source, replay_exe, native_manifest,
                       native_target, native_exe, mutated_row, mutated_expected, source_hashes):
    """Build, replay and retain evidence for a selected scalar or basic-point campaign."""
    fixture = fixture_text(rows)
    fixture_path = evidence / "cases.tsv"
    fixture_path.write_text(fixture)
    expected = {row[0]: row[4] for row in rows}
    env = dict(os.environ, RUSTFLAGS=RUSTFLAGS, CARGO_TARGET_DIR=str(native_target))
    cargo = ["rustup", "run", TOOLCHAIN, "cargo"]
    metadata = json.loads(run(cargo + ["metadata", "--locked", "--format-version", "1",
                                       "--manifest-path", str(native_manifest)],
                             evidence / "native-metadata", env=env))
    lock = native_manifest.parent / "Cargo.lock"
    lock_hash = digest(lock)
    dependencies, native_tracked = native_sources(metadata, lock, evidence)
    run(cargo + ["build", "--locked", "--release", "--manifest-path", str(native_manifest)],
        evidence / "native-build", env=env)
    binary = native_target / "release" / native_exe
    binary_hash = digest(binary)
    first = run([str(binary)], evidence / "native-first", stdin=fixture)
    second = run([str(binary)], evidence / "native-second", stdin=fixture)
    if first != second:
        raise RuntimeError("native runs disagree")
    compare("Rust", observations(first), expected)
    run(["lake", "--wfail", "build", replay_exe], evidence / "lean-build")
    executable = ROOT / ".lake/build/bin" / replay_exe
    compiled = compiled_snapshot(replay_source, executable)
    lean = observations(run([str(executable), str(fixture_path)], evidence / "lean-replay"))
    compare("Lean", lean, expected)
    controls = comparison_controls(rows, lean, binary, executable, evidence,
                                   mutated_row, mutated_expected)
    require_unchanged("compared source", source_hashes, source_snapshot(source_paths))
    require_unchanged("compiled Lean artifact", compiled,
                      compiled_snapshot(replay_source, executable))
    require_unchanged("native registry source", native_tracked,
                      {path: digest(path) for path in native_tracked})
    require_unchanged("native binary and lock", {"binary": binary_hash, "lock": lock_hash},
                      {"binary": digest(binary), "lock": digest(lock)})
    (evidence / "Cargo.lock").write_bytes(lock.read_bytes())
    compiler = run(["rustup", "run", TOOLCHAIN, "rustc", "-vV"], evidence / "rustc-version")
    cfg = run(["rustup", "run", TOOLCHAIN, "rustc", *RUSTFLAGS.split(), "--print", "cfg"],
              evidence / "rustc-cfg")
    lean_version = run(["lake", "env", "lean", "--version"], evidence / "lean-version")
    prefix = run(["lake", "env", "lean", "--print-prefix"], evidence / "lean-prefix").strip()
    poison_control = next(control for control in controls
                          if control["name"] == "expected-column-independence")
    return {
        "status": "passed", "cases": len(rows), "native_runs": 2,
        "negative_controls": sum(control["status"] == "rejected" for control in controls),
        "expected_column_independence_cases": poison_control["cases"],
        "operations": dict(sorted(Counter(row[1] for row in rows).items())),
        "curve25519_dalek": "4.1.3", "upstream_revision": DALEK_REVISION,
        "toolchain": TOOLCHAIN, "rustflags": RUSTFLAGS, "rustc_cfg": cfg.splitlines(),
        "rustc": compiler.strip(), "lean": lean_version.strip(), "python": sys.version,
        "binaries": {"native": binary_hash, "lean": digest(executable),
                     "lean_runtime": digest(Path(prefix) / "bin/lean")},
        "lean_execution": {"command": [str(executable), str(fixture_path)],
                           "mode": "compiled executable", "compiled_modules": compiled},
        "lean_toolchain_sha256": digest(ROOT / "lean-toolchain"),
        "lake_manifest_sha256": digest(ROOT / "lake-manifest.json"),
        "sources": source_hashes,
        "native_source_checksums_verified": {name: len(data["sources"])
                                              for name, data in dependencies.items()},
        "source_and_compiled_artifact_stability": "checked before and after replay"
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence-dir", type=Path, required=True)
    parser.add_argument("--random-cases", type=int, default=64,
                        help="unchanged legacy corpus size (fixed seed 0x2022)")
    parser.add_argument("--campaign-cases", type=int, default=0,
                        help="extra independently generated rows, plus explicit boundary coverage")
    parser.add_argument("--seed", type=lambda text: int(text, 0), default=0x5CA1A2022,
                        help="campaign seed as a decimal or 0x-prefixed integer")
    args = parser.parse_args()
    if args.random_cases < 0 or args.campaign_cases < 0:
        parser.error("case counts must be nonnegative")
    started = time.perf_counter()
    evidence = args.evidence_dir.resolve()
    evidence.mkdir(parents=True, exist_ok=False)
    manifest = HERE / "rust/Cargo.toml"
    source_paths = implementation_sources(REPLAY_SOURCE) + [
        HERE / "run-scalars.py", manifest, HERE / "rust/src/main.rs", ROOT / "lakefile.lean",
        ROOT / "lean-toolchain", ROOT / "lake-manifest.json"]
    source_hashes = source_snapshot(source_paths)
    baseline = fixtures(args.random_cases)
    baseline_path = evidence / "baseline.tsv"
    baseline_path.write_text(fixture_text(baseline))
    campaign, coverage = campaign_fixtures(args.campaign_cases, args.seed)
    campaign_path = evidence / "campaign.tsv"
    campaign_path.write_text(fixture_text(campaign))
    rows = baseline + campaign
    generation_seconds = time.perf_counter() - started
    print(f"Generated {len(baseline)} legacy and {len(campaign)} campaign scalar cases "
          f"in {generation_seconds:.2f}s; seed={args.seed}.", flush=True)
    # The old expected column remains zero, while both actual implementations must return one.
    mutated = (baseline[0][0], "reduce", encode(1), encode(0), baseline[0][4])
    result = execute_comparison(
        evidence, rows, source_paths, REPLAY_SOURCE, REPLAY_EXE, manifest,
        ROOT / ".lake/zk-scalar-native", "solanalib-zk-scalar-reference", mutated, encode(1),
        source_hashes)
    result["baseline"] = {"cases": len(baseline), "random_cases": args.random_cases,
                          "seed": 0x2022, "fixture_sha256": digest(baseline_path)}
    result["campaign"] = dict(coverage, fixture_sha256=digest(campaign_path))
    result["canonical_results"] = dict(sorted(Counter(
        f"{row[1]}:{'rejected' if row[4] == 'none' else 'accepted'}"
        for row in rows if row[1].startswith("canonical")).items()))
    binary_operations = {"add", "sub", "mul", "canonical-add", "canonical-sub", "canonical-mul"}
    result["distinct_operation_inputs"] = len({
        (row[1], row[2], row[3] if row[1] in binary_operations else "") for row in rows})
    result["seconds"] = {"fixture_generation": generation_seconds,
                         "total": time.perf_counter() - started}
    result["artifacts"] = {path.name: digest(path) for path in sorted(evidence.iterdir())
                           if path.is_file()}
    result["boundary"] = (
        "Finite returned-value comparison of public reducing and canonical scalar constructors, "
        "wide 512-bit reduction, actual From<u64>, and scalar arithmetic. "
        "Arithmetic operands come from supported public constructors; no invalid noncanonical "
        "stored Rust Scalars are fabricated. Integer expected values are independent of both "
        "implementations. No timing claim or general arithmetic/Rust equivalence proof.")
    (evidence / "manifest.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"Passed {len(rows)} scalar cases against Rust, Lean and integer arithmetic; "
          f"two native runs and {result['negative_controls']} rejected controls.")
    print(evidence)


if __name__ == "__main__":
    main()
