#!/usr/bin/env python3
"""Compare nine direct verifiers with pinned SDK calls and actual Merlin transcript replay."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor, as_completed
import copy
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import tarfile
import time
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SCALAR_HELPERS = ROOT / 'Math/Conformance/run-scalars.py'
HELPERS = importlib.util.spec_from_file_location("scalar_comparison", SCALAR_HELPERS)
COMMON = importlib.util.module_from_spec(HELPERS)
HELPERS.loader.exec_module(COMMON)
SDK_REVISION = "509d67bb656a61f1be121a66afebb4338401ffb0"
SDK_VERSION = "8.0.1"
REGISTRY = "registry+https://github.com/rust-lang/crates.io-index"
ARCHIVES = {
    "solana-zk-sdk": (SDK_VERSION, "a18fd5e2a38748586f3e91010ab21acc3d3c10e1f64848b5d1e8943ac3f2ca70"),
    "solana-zk-sdk-pod": ("0.1.2", "a800583b7a4cea3e851686af162cc6e4712eef97fa91dfa9aca2459b95c84777"),
    "curve25519-dalek": ("4.1.3", "97fb8b7c4503de7d6ae7b42ab72a5a59857b4c937ec27a3d4539dba95b5ab2be"),
    "merlin": ("3.0.0", "58c38e2799fc0978b65dfff8023ec7843e2330bb462f19198840b34b6582397d"),
}
AGAVE_REFERENCE = HERE / "rust-verifiers/fixtures/agave-4.4.2-sdk-closure.json"
AGAVE_REFERENCE_SHA256 = "690ebd3d62639c3481ef79ec344b507b7d518b1c068c3e1475c5715adf4374cc"
HOST_RUSTFLAGS = "-C overflow-checks=off -C debug-assertions=off"
RESULTS = {"ok", "identity", "transcript", "deserialization", "algebraic", "multiscalar"}
REGRESSIONS = HERE / "rust-verifiers/fixtures/regression-138.jsonl"
REGRESSION_SHA256 = "d7b20fdea5430c26ab5db88249d4f38cd4a0e41c9e2e85dc225b524ed7a070c3"

# Fixed public-input positions and serialized proof chunks are source interface facts.
FAMILIES = {
    "pubkey": {"publics": 1, "chunks": 2, "announcements": [0], "scalars": [1],
               "public_guards": [0], "announcement_guards": [0]},
    "zero": {"publics": 3, "chunks": 3, "announcements": [0, 1], "scalars": [2],
             "public_guards": [0, 1, 2], "announcement_guards": [0]},
    "ct-commitment": {"publics": 4, "chunks": 6, "announcements": [0, 1, 2],
                      "scalars": [3, 4, 5], "public_guards": [0, 1, 2, 3],
                      "announcement_guards": [0, 1, 2]},
    "ct-ciphertext": {"publics": 6, "chunks": 7, "announcements": [0, 1, 2, 3],
                      "scalars": [4, 5, 6], "public_guards": [0, 1, 2, 3],
                      "announcement_guards": [0, 1, 2, 3]},
    "grouped2": {"publics": 5, "chunks": 5, "announcements": [0, 1, 2],
                 "scalars": [3, 4], "public_guards": [0, 2],
                 "announcement_guards": [0, 1]},
    "grouped3": {"publics": 7, "chunks": 6, "announcements": [0, 1, 2, 3],
                 "scalars": [4, 5], "public_guards": [0, 1, 3],
                 "announcement_guards": [0, 1, 2]},
    "batched2": {"publics": 8, "chunks": 5, "announcements": [0, 1, 2],
                 "scalars": [3, 4], "public_guards": [0, 2, 3],
                 "announcement_guards": [0, 1]},
    "batched3": {"publics": 11, "chunks": 6, "announcements": [0, 1, 2, 3],
                 "scalars": [4, 5], "public_guards": [0, 1, 3, 4],
                 "announcement_guards": [0, 1, 2]},
    "percentage": {"publics": 3, "chunks": 8, "announcements": [0, 3, 4],
                   "scalars": [1, 2, 5, 6, 7], "public_guards": [0, 1, 2],
                   "announcement_guards": [0, 1, 2]},
}


def read_jsonl(text, description):
    """Parse a total observation set, rejecting duplicate IDs and malformed rows."""
    result = {}
    for index, line in enumerate(text.splitlines(), 1):
        if not line.strip():
            raise ValueError(f"{description}: empty row {index}")
        row = json.loads(line)
        if not isinstance(row, dict) or not isinstance(row.get("id"), str) or not row["id"]:
            raise ValueError(f"{description}: invalid case identity on row {index}")
        if row["id"] in result:
            raise ValueError(f"{description}: duplicate case {row['id']}")
        result[row["id"]] = row
    if not result:
        raise ValueError(f"{description}: no observations")
    return result


def write_jsonl(path, rows):
    path.write_text("".join(json.dumps(row, separators=(",", ":")) + "\n" for row in rows))


def hex_bytes(value, length, description):
    """Require an exact, lowercase hexadecimal byte encoding."""
    if not isinstance(value, str) or len(value) != length * 2 or value.lower() != value:
        raise ValueError(f"{description}: invalid hexadecimal width or case")
    try:
        decoded = bytes.fromhex(value)
    except ValueError as error:
        raise ValueError(f"{description}: invalid hexadecimal encoding") from error
    if len(decoded) != length or decoded.hex() != value:
        raise ValueError(f"{description}: noncanonical hexadecimal encoding")
    return decoded


def validate_fixtures(cases):
    """Validate fixture framing without deriving the expected verifier result."""
    keys = {"id", "family", "publics", "proof", "cap", "g", "h", "challenges", "tags"}
    for key, row in cases.items():
        if set(row) != keys or row["family"] not in FAMILIES:
            raise ValueError(f"{key}: unexpected fixture fields or verifier family")
        shape = FAMILIES[row["family"]]
        if not isinstance(row["publics"], list) or len(row["publics"]) != shape["publics"]:
            raise ValueError(f"{key}: wrong number of public points")
        for index, point in enumerate(row["publics"]):
            hex_bytes(point, 32, f"{key}: public point {index}")
        hex_bytes(row["g"], 32, f"{key}: generator G")
        hex_bytes(row["h"], 32, f"{key}: generator H")
        if not isinstance(row["proof"], str) or len(row["proof"]) % 2:
            raise ValueError(f"{key}: invalid proof byte framing")
        hex_bytes(row["proof"], len(row["proof"]) // 2, f"{key}: proof")
        if not isinstance(row["cap"], str) or not row["cap"].isdigit():
            raise ValueError(f"{key}: cap must be a decimal string")
        if not 0 <= int(row["cap"]) < 2**64:
            raise ValueError(f"{key}: cap exceeds u64")
        if not isinstance(row["challenges"], list):
            raise ValueError(f"{key}: malformed challenge tape")
        for index, challenge in enumerate(row["challenges"]):
            hex_bytes(challenge, 64, f"{key}: challenge {index}")
        if not isinstance(row["tags"], list) or not all(isinstance(t, str) for t in row["tags"]):
            raise ValueError(f"{key}: malformed coverage tags")


def result_map(rows):
    result = {}
    for key, row in rows.items():
        if row.get("result") not in RESULTS:
            raise ValueError(f"{key}: unknown verifier result {row.get('result')}")
        if row.get("stage") not in {"verify", "parser"}:
            raise ValueError(f"{key}: unknown observation stage {row.get('stage')}")
        result[key] = (row["stage"], row["result"])
    return result


def state_map(rows):
    result = {}
    for key, row in rows.items():
        hex_bytes(row.get("probe"), 32, f"{key}: transcript probe")
        result[key] = (row["stage"], row["result"], row["probe"])
    return result


def validate_lean(cases, rows):
    """Check event framing and that every supplied challenge was consumed exactly once."""
    COMMON.compare("Lean case IDs", {key: None for key in rows}, {key: None for key in cases})
    for key, row in rows.items():
        if row.get("tape_exhausted") is not False:
            raise ValueError(f"{key}: Lean exhausted the supplied challenge tape")
        if not isinstance(row.get("events"), list):
            raise ValueError(f"{key}: invalid transcript event list")
        challenges = []
        for event in row["events"]:
            if not isinstance(event, dict) or set(event) != {"kind", "label", "data"}:
                raise ValueError(f"{key}: malformed transcript event")
            if event["kind"] not in {"append", "challenge"}:
                raise ValueError(f"{key}: unknown transcript event kind")
            for field in ["label", "data"]:
                value = event[field]
                if not isinstance(value, str) or len(value) % 2:
                    raise ValueError(f"{key}: malformed event {field}")
                hex_bytes(value, len(value) // 2, f"{key}: event {field}")
            if event["kind"] == "challenge":
                hex_bytes(event["data"], 64, f"{key}: challenge event")
                challenges.append(event["data"])
        if challenges != cases[key]["challenges"]:
            raise ValueError(f"{key}: consumed challenge events disagree with the fixture tape")
        if row.get("challenges_used") != len(challenges):
            raise ValueError(f"{key}: wrong consumed-challenge count")
        if row.get("stage") == "parser" and (row["result"] != "deserialization" or row["events"]):
            raise ValueError(f"{key}: parser failure must precede all verifier transcript events")


def require_coverage(cases, native):
    """Use actual SDK results to enforce the source guard and positive-edge inventory."""
    report = {}
    for family, shape in FAMILIES.items():
        selected = [row for row in cases.values() if row["family"] == family]
        if not selected:
            raise ValueError(f"missing verifier family: {family}")
        required = {"sdk-constructor": "ok", "success": "ok"}
        for index in shape["public_guards"]:
            required[f"public-identity:{index}"] = "identity"
        for index in range(len(shape["announcements"])):
            required[f"announcement-identity:{index}"] = (
                "transcript" if index in shape["announcement_guards"] else "algebraic")
            required[f"malformed-announcement:{index}"] = "deserialization"
        for index in range(len(shape["scalars"])):
            required[f"scalar-mutation:{index}"] = "algebraic"
        if family in {"grouped2", "grouped3", "batched2", "batched3"}:
            required["allowed-zero-auditor"] = "ok"
            required["allowed-zero-handles"] = "ok"
        if family in {"batched2", "batched3"}:
            required["combined-identity-handles"] = "ok"
        if family == "ct-ciphertext":
            required["allowed-zero-second-ciphertext"] = "ok"
        if family == "ct-commitment":
            required["allowed-zero-opening"] = "ok"
            required["allowed-zero-y-r"] = "ok"
        if family in {"ct-commitment", "ct-ciphertext", "percentage"}:
            required["nonzero-cancellation"] = "transcript"
        if family == "percentage":
            required["percentage-max"] = "ok"
            required["percentage-equality"] = "ok"
            required["simulated-equality-cancellation"] = "transcript"
            required["simulated-max-cancellation"] = "transcript"
        covered = {}
        for tag, expected in required.items():
            ids = [row["id"] for row in selected
                   if tag in row["tags"] and native[row["id"]]["result"] == expected]
            if not ids:
                raise ValueError(f"{family}: no native {expected} case for {tag}")
            covered[tag] = ids
        excluded = [row["id"] for row in selected if "honest-zero-nonce" in row["tags"]
                    and native[row["id"]]["result"] == "transcript"]
        if not excluded:
            raise ValueError(f"{family}: no honest zero-nonce rejection case")
        covered["honest-zero-nonce"] = excluded
        report[family] = {
            "cases": len(selected),
            "results": dict(sorted(Counter(native[row["id"]]["result"]
                                           for row in selected).items())),
            "required_categories": covered,
            "tags": dict(sorted(Counter(tag for row in selected for tag in row["tags"]
                                        if not tag.startswith("mutation-bytes:")).items())),
        }
    return report


def regression_coverage(cases):
    """Require every original regression byte, preserving its original context and tape."""
    if COMMON.digest(REGRESSIONS) != REGRESSION_SHA256:
        raise ValueError("the frozen 138-case regression artifact changed")
    regressions = read_jsonl(REGRESSIONS.read_text(), "frozen regressions")
    if len(regressions) != 138:
        raise ValueError("wrong frozen regression count")
    for key, original in regressions.items():
        if cases.get(key) != original:
            raise ValueError(f"frozen regression missing or changed: {key}")
    return {"cases": 138, "sha256": REGRESSION_SHA256,
            "origin": "Frozen SDK 7.0.1 fixtures, replayed unchanged against the selected SDK target."}


def campaign_report(cases, native):
    """Measure distinct source inputs and separate parser calls from verifier calls."""
    def digest(value):
        return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":"))
                              .encode()).hexdigest()

    report = {}
    plan = []
    for family in FAMILIES:
        selected = [row for row in cases.values() if row["family"] == family]
        verification = [row for row in selected if native[row["id"]]["stage"] == "verify"]
        parsing = [row for row in selected if native[row["id"]]["stage"] == "parser"]
        generated = [row for row in selected if "campaign" in row["tags"]]
        kinds = Counter(tag.removeprefix("campaign-kind:") for row in generated
                        for tag in row["tags"] if tag.startswith("campaign-kind:"))
        distinct_verify = {digest([row["publics"], row["proof"], row["cap"]])
                           for row in verification}
        if len(distinct_verify) != len(verification):
            raise ValueError(f"{family}: duplicate verifier inputs apart from transcript context")
        unmodified = [row for row in generated
                      if "campaign-kind:unmodified-constructor" in row["tags"]]
        report[family] = {
            "verifier_cases": len(verification), "parser_cases": len(parsing),
            "distinct_verifier_inputs_excluding_context": len(distinct_verify),
            "distinct_parser_byte_inputs": len({row["proof"] for row in parsing}),
            "distinct_public_inputs": len({digest([row["publics"], row["cap"]]) for row in verification}),
            "distinct_contexts": len({row["id"] for row in selected}),
            "unmodified_constructor_cases": len(unmodified),
            "unmodified_constructor_results": dict(sorted(Counter(
                native[row["id"]]["result"] for row in unmodified).items())),
            "verifier_results": dict(sorted(Counter(native[row["id"]]["result"]
                                                    for row in verification).items())),
            "parser_results": dict(sorted(Counter(native[row["id"]]["result"]
                                                  for row in parsing).items())),
            "mutation_kinds": dict(sorted(kinds.items())),
            "mutated_slots": dict(sorted(Counter(tag for row in generated for tag in row["tags"]
                                                   if tag.startswith("mutated-")).items())),
        }
        plan.extend({k: row[k] for k in ["id", "family", "publics", "cap", "tags"]}
                    for row in generated)
    return {
        "families": report,
        "verifier_cases": sum(r["verifier_cases"] for r in report.values()),
        "parser_cases": sum(r["parser_cases"] for r in report.values()),
        "seeded_design_sha256": digest(plan),
        "design_hash_scope": "IDs, public inputs, caps, mutation recipes and explicitly "
                             "replaced bytes; excludes OsRng proof fields and challenge tapes.",
    }


def run_lean(cases, fixture_path, executable, evidence, workers):
    """Run independent fixture partitions using the same compiled direct Lean executable."""
    workers = min(workers, max(1, (len(cases) + 255) // 256))
    if workers == 1:
        return COMMON.run([str(executable), str(fixture_path)], evidence / "lean-replay"), 1
    directory = evidence / "lean-partitions"
    directory.mkdir()
    rows = list(cases.values())
    width = (len(rows) + workers - 1) // workers
    inputs = []
    for start in range(0, len(rows), width):
        index = len(inputs)
        path = directory / f"cases-{index:02}.jsonl"
        write_jsonl(path, rows[start:start + width])
        inputs.append(path)
    outputs = [None] * len(inputs)
    with ThreadPoolExecutor(max_workers=workers) as pool:
        pending = {pool.submit(COMMON.run, [str(executable), str(path)],
                               directory / f"replay-{index:02}"): index
                   for index, path in enumerate(inputs)}
        for completed, future in enumerate(as_completed(pending), 1):
            outputs[pending[future]] = future.result()
            print(f"Lean replay partitions completed: {completed}/{len(inputs)}", flush=True)
    return "".join(outputs), len(inputs)


def check_seed_reproduction(args, cases, inventory, binary, evidence, env):
    """Regenerate the seeded design while leaving native OsRng proof sampling unchanged."""
    directory = evidence / "seed-reproduction"
    directory.mkdir()
    fixture_path = directory / "cases.jsonl"
    COMMON.run([str(binary), "campaign", str(fixture_path), str(REGRESSIONS),
                str(args.seed), str(args.campaign_cases), str(args.parser_cases)],
               directory / "generation", env=env)
    alternate = read_jsonl(fixture_path.read_text(), "seed reproduction fixtures")
    validate_fixtures(alternate)
    regression_coverage(alternate)
    native = read_jsonl(COMMON.run([str(binary), "observe", str(fixture_path)],
                                  directory / "native", env=env), "seed reproduction observations")
    regenerated = campaign_report(alternate, native)
    if regenerated["seeded_design_sha256"] != inventory["seeded_design_sha256"]:
        raise RuntimeError("the same seed did not reproduce the fixture design")
    generated = [row for row in cases.values() if "campaign" in row["tags"]]
    changed = sum(row["proof"] != alternate[row["id"]]["proof"] for row in generated)
    return {"seed": args.seed, "generated_cases": len(generated),
            "seeded_design_sha256": regenerated["seeded_design_sha256"],
            "all_design_inputs_reproduced": True,
            "different_native_proof_serializations": changed,
            "boundary": "The seed reproduces public inputs, witnesses and mutation recipes. "
                        "SDK constructors retain OsRng; exact proof and challenge replay uses "
                        "the primary recorded fixture bytes, not the seed alone."}


def transcript_inventory(cases, lean):
    """Count the checked events without treating the provider as a formal Merlin model."""
    report = {}
    for family in FAMILIES:
        selected = [row for key, row in lean.items() if cases[key]["family"] == family]
        report[family] = {
            "append_events": sum(event["kind"] == "append" for row in selected for event in row["events"]),
            "challenge_events": sum(row["challenges_used"] for row in selected),
            "final_probe_comparisons": len(selected),
            "verifier_challenge_counts": dict(sorted(Counter(
                row["challenges_used"] for row in selected if row["stage"] == "verify").items())),
            "parser_returns_without_events": sum(row["stage"] == "parser" for row in selected),
        }
    return {"families": report,
            "append_events": sum(row["append_events"] for row in report.values()),
            "challenge_events": sum(row["challenge_events"] for row in report.values()),
            "challenge_bytes": 64 * sum(row["challenge_events"] for row in report.values()),
            "final_probe_comparisons": len(cases)}


def captured_rejection(command, log, env):
    """Require rejection by the actual native transcript replayer, retaining both streams."""
    result = subprocess.run(command, cwd=ROOT, env=env, capture_output=True, text=True)
    log.with_suffix(".stdout").write_text(result.stdout)
    log.with_suffix(".stderr").write_text(result.stderr)
    if result.returncode == 0:
        raise RuntimeError(f"negative control unexpectedly passed: {log.name}")


def negative_controls(cases, native, lean, binary, fixture_path, evidence, env):
    """Exercise result, entry-stage, cardinality, challenge and final-state rejection."""
    expected = result_map(native)
    observed = result_map(lean)
    first_key = next(iter(observed))
    damaged = dict(observed)
    stage, result = damaged[first_key]
    damaged[first_key] = (stage, "algebraic" if result == "ok" else "ok")
    COMMON.reject_control("changed-result", damaged, expected)
    changed_stage = dict(observed)
    changed_stage[first_key] = ("parser" if stage == "verify" else "verify", result)
    COMMON.reject_control("changed-entry-stage", changed_stage, expected)
    missing = dict(observed)
    missing.pop(first_key)
    COMMON.reject_control("missing-observation", missing, expected)

    with_challenge = next((key for key, row in lean.items()
                           if any(event["kind"] == "challenge" for event in row["events"])), None)
    if with_challenge is None:
        raise ValueError("no challenge event available for transcript controls")
    corrupted = dict(lean)
    corrupted[with_challenge] = copy.deepcopy(lean[with_challenge])
    event = next(event for event in corrupted[with_challenge]["events"]
                 if event["kind"] == "challenge")
    value = bytearray.fromhex(event["data"])
    value[0] ^= 1
    event["data"] = value.hex()
    challenge_control = evidence / "control-challenge.jsonl"
    write_jsonl(challenge_control, corrupted.values())
    captured_rejection([str(binary), "replay", str(fixture_path), str(challenge_control)],
                       evidence / "control-challenge", env)

    extra = dict(lean)
    extra[with_challenge] = copy.deepcopy(lean[with_challenge])
    extra[with_challenge]["events"].append({
        "kind": "append", "label": b"conformance-extra".hex(), "data": "00"})
    state_control = evidence / "control-final-state.jsonl"
    write_jsonl(state_control, extra.values())
    replay = read_jsonl(COMMON.run(
        [str(binary), "replay", str(fixture_path), str(state_control)],
        evidence / "control-final-state", env=env), "final-state control")
    COMMON.reject_control("changed-final-transcript", state_map(replay), state_map(native))
    return ["changed-result", "changed-entry-stage", "missing-observation", "changed-challenge-byte",
            "changed-final-transcript"]


def native_source_evidence(metadata, evidence):
    """Authenticate the SDK dependency graph and every unpacked registry package file."""
    if COMMON.digest(AGAVE_REFERENCE) != AGAVE_REFERENCE_SHA256:
        raise ValueError("the authenticated Agave SDK package reference changed")
    target = json.loads(AGAVE_REFERENCE.read_text())
    target_packages = {(p["name"], p["version"], p.get("source")): p
                       for p in target["packages"]}
    lock = tomllib.loads((HERE / "rust-verifiers/Cargo.lock").read_text())
    locked = {(p["name"], p["version"], p.get("source")): p for p in lock["package"]}
    packages = {p["id"]: p for p in metadata["packages"]}
    nodes = {node["id"]: node for node in metadata["resolve"]["nodes"]}
    for name, (version, checksum) in ARCHIVES.items():
        selected = [p for p in packages.values() if p["name"] == name]
        if len(selected) != 1 or selected[0]["version"] != version:
            raise ValueError(f"native oracle resolved an unexpected {name} version")
        key = (name, version, selected[0]["source"])
        if key[2] != REGISTRY or locked[key]["checksum"] != checksum:
            raise ValueError(f"native oracle did not select the authenticated {name} archive")
    sdk = next(p for p in packages.values() if p["name"] == "solana-zk-sdk")
    closure = set()
    pending = [sdk["id"]]
    while pending:
        identity = pending.pop()
        if identity in closure:
            continue
        closure.add(identity)
        pending.extend(nodes[identity]["dependencies"])
    for identity in closure:
        package = packages[identity]
        key = (package["name"], package["version"], package["source"])
        if key not in target_packages or locked[key]["checksum"] != target_packages[key]["checksum"]:
            raise ValueError(f"SDK dependency is outside the authenticated Agave package closure: {key}")

    records = {}
    for package in sorted(packages.values(), key=lambda p: p["id"]):
        if package["source"] is None:
            if package["id"] != metadata["resolve"]["root"]:
                raise ValueError("unexpected local dependency in native oracle")
            continue
        name, version = package["name"], package["version"]
        key = (name, version, package["source"])
        if package["source"] != REGISTRY:
            raise ValueError(f"unexpected non-registry dependency: {key}")
        directory = Path(package["manifest_path"]).parent
        archive = directory.parents[2] / "cache" / directory.parent.name / f"{name}-{version}.crate"
        checksum = locked[key]["checksum"]
        if COMMON.digest(archive) != checksum:
            raise ValueError(f"registry archive checksum mismatch: {name} {version}")
        files = {}
        with tarfile.open(archive) as crate:
            for member in crate.getmembers():
                if not member.isfile():
                    continue
                relative = Path(member.name).relative_to(f"{name}-{version}")
                if ".." in relative.parts:
                    raise ValueError(f"registry archive has an invalid path: {member.name}")
                expected = hashlib.sha256(crate.extractfile(member).read()).hexdigest()
                if COMMON.digest(directory / relative) != expected:
                    raise ValueError(f"unpacked registry source differs from archive: {name}/{relative}")
                files[relative.as_posix()] = expected
        vcs_path = directory / ".cargo_vcs_info.json"
        vcs = json.loads(vcs_path.read_text()) if vcs_path.exists() else None
        records[f"{name} {version}"] = {
            "source": package["source"], "archive_sha256": checksum,
            "archive": str(archive), "directory": str(directory), "vcs": vcs,
            "sdk_dependency": package["id"] in closure,
            "features": sorted(nodes[package["id"]]["features"]), "files": files,
        }

    package_root = Path(sdk["manifest_path"]).parent
    vcs = records[f"solana-zk-sdk {SDK_VERSION}"]["vcs"]
    if vcs["git"]["sha1"] != SDK_REVISION or vcs["path_in_vcs"] != "zk-sdk":
        raise ValueError("SDK archive metadata identifies an unexpected source revision")
    original_lock = (package_root / "Cargo.lock").read_bytes()
    (evidence / "SDK-Cargo.lock").write_bytes(original_lock)
    (evidence / "AgaveSDK-closure.json").write_bytes(AGAVE_REFERENCE.read_bytes())
    repository_dalek = [p["version"] for p in tomllib.loads(original_lock.decode())["package"]
                        if p["name"] == "curve25519-dalek"]
    report = {"sdk_revision": SDK_REVISION, "sdk_version": SDK_VERSION,
              "cargo_source": sdk["source"], "sdk_package_root": str(package_root),
              "archive_sha256": ARCHIVES["solana-zk-sdk"][1],
              "repository_locked_dalek": repository_dalek,
              "harness_selected_dalek": "4.1.3",
              "agave_package_reference": {
                  "release": target["agave_release"], "revision": target["agave_revision"],
                  "cargo_lock_sha256": target["cargo_lock_sha256"],
                  "closure_sha256": AGAVE_REFERENCE_SHA256,
                  "resolved_sdk_packages": len(closure), "all_versions_and_archives_match": True,
              },
              "dependency_profile": "Every resolved SDK dependency uses a version and archive "
                                    "from the authenticated Agave 4.4.2 SDK package closure. "
                                    "The harness retains its own feature graph, compiler and "
                                    "explicit serial/u64 comparison profile; this is not a "
                                    "reproduction of the complete deployed validator build. "
                                    "The packaged SDK Cargo.lock selects Dalek " +
                                    ", ".join(repository_dalek) + "; the harness and Agave "
                                    "select exactly 4.1.3.",
              "entry_binding": "build.rs binds the original private sigma_proofs module "
                               "files into this test crate using #[path], without changing "
                               "their bytes or bodies. SDK encryption/errors/transcript "
                               "types are re-exported from the authenticated registry dependency. "
                               "This is a test entry binding, not an exported SDK API.",
              "source_packages": records,
              "harness_only_packages": [f"{p['name']} {p['version']}" for p in packages.values()
                                        if p["id"] not in closure],
              "packages": [{"name": p["name"], "version": p["version"], "source": p["source"]}
                           for p in sorted(packages.values(), key=lambda p: p["id"])]}
    (evidence / "native-sources.json").write_text(json.dumps(report, indent=2) + "\n")
    return report


def dalek_backend_output(target):
    """Record the backend selections emitted by the compiled Dalek build script."""
    output = {}
    for path in sorted((target / "release/build").glob("curve25519-dalek-*/output")):
        output[path.parent.name] = [line for line in path.read_text().splitlines()
                                   if "curve25519_dalek_backend" in line or "curve25519_dalek_bits" in line]
    if not output:
        raise RuntimeError("missing Dalek backend build evidence")
    return output


def host_replay(native, binary_name, fixture_path, lean_path, evidence, env):
    """Compare the same frozen inputs with ordinary host Dalek backend selection."""
    target = ROOT / ".lake/zk-verifier-native-sdk8-host"
    host_env = dict(env, RUSTFLAGS=HOST_RUSTFLAGS, CARGO_TARGET_DIR=str(target))
    manifest = HERE / "rust-verifiers/Cargo.toml"
    COMMON.run(["rustup", "run", COMMON.TOOLCHAIN, "cargo", "build", "--release", "--locked",
                "--manifest-path", str(manifest)], evidence / "host-native-build", env=host_env)
    binary = target / "release" / binary_name
    before = COMMON.digest(binary)
    first = COMMON.run([str(binary), "observe", str(fixture_path)],
                       evidence / "host-native-first", env=host_env)
    second = COMMON.run([str(binary), "observe", str(fixture_path)],
                        evidence / "host-native-second", env=host_env)
    if first != second:
        raise RuntimeError("ordinary-host SDK observations differ between repeated runs")
    observations = read_jsonl(first, "ordinary-host SDK observations")
    COMMON.compare("ordinary-host native results and probes", state_map(observations), state_map(native))
    replay = read_jsonl(COMMON.run([str(binary), "replay", str(fixture_path), str(lean_path)],
                                  evidence / "host-merlin-replay", env=host_env), "host Merlin replay")
    COMMON.compare("ordinary-host Merlin final states", state_map(replay), state_map(native))
    if COMMON.digest(binary) != before:
        raise RuntimeError("ordinary-host native executable changed during replay")
    backend = dalek_backend_output(target)
    return {"rustflags": HOST_RUSTFLAGS, "binary_sha256": before, "native_runs": 2,
            "cases": len(observations), "backend_build_output": backend,
            "all_results_challenges_and_final_probes_match": True,
            "boundary": "Finite native output comparison under ordinary host Dalek dispatch; "
                        "this adds no formal SIMD or runtime-dispatch correctness theorem."}


def source_paths():
    paths = [Path(__file__), SCALAR_HELPERS, HERE / "rust-verifiers/Cargo.toml",
             HERE / "rust-verifiers/build.rs", HERE / "rust-verifiers/Cargo.lock",
             REGRESSIONS, AGAVE_REFERENCE,
             HERE / "SolanalibTest/Conformance/ZkVerifiersMain.lean"]
    paths += sorted((HERE / "rust-verifiers/src").rglob("*.rs"))
    paths += sorted((HERE / "SolanalibTest/Conformance/ZkVerifiers").rglob("*.lean"))
    paths += COMMON.implementation_sources(HERE / "SolanalibTest/Conformance/ZkVerifiersMain.lean")
    return sorted(set(paths))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence-dir", type=Path, required=True)
    parser.add_argument("--fixtures", type=Path,
                        help="replay exactly this frozen corpus; skip new campaign generation")
    parser.add_argument("--campaign-cases", type=int, default=4096,
                        help="fresh parsed-proof verifier cases in addition to 138 regressions")
    parser.add_argument("--parser-cases", type=int, default=1024,
                        help="additional malformed scalar/length cases, reported separately")
    parser.add_argument("--seed", type=lambda value: int(value, 0), default=0x2022,
                        help="seed for keys, witnesses, contexts and mutations; SDK OsRng is unchanged")
    parser.add_argument("--workers", type=int, default=4,
                        help="parallel direct Lean replay processes after one focused build")
    parser.add_argument("--host-replay", action="store_true",
                        help="also compare the frozen corpus with ordinary host Dalek backend selection")
    parser.add_argument("--check-seed", action="store_true",
                        help="regenerate the design to check seed reproducibility; native OsRng is unchanged")
    args = parser.parse_args()
    if args.campaign_cases < 0 or args.parser_cases < 0 or not 0 <= args.seed < 2**64:
        parser.error("case counts must be nonnegative and seed must fit u64")
    if not 1 <= args.workers <= 32:
        parser.error("workers must be between 1 and 32")
    if args.check_seed and args.fixtures:
        parser.error("--check-seed requires campaign generation, not --fixtures")
    evidence = args.evidence_dir.resolve()
    evidence.mkdir(parents=True, exist_ok=False)
    env = dict(os.environ, RUSTFLAGS=COMMON.RUSTFLAGS,
               CARGO_TARGET_DIR=str(ROOT / ".lake/zk-verifier-native-sdk8"))
    env.pop("CARGO_ENCODED_RUSTFLAGS", None)
    started = time.perf_counter()
    timings = {}
    manifest = HERE / "rust-verifiers/Cargo.toml"
    metadata_text = COMMON.run(
        ["rustup", "run", COMMON.TOOLCHAIN, "cargo", "metadata", "--format-version", "1",
         "--locked", "--manifest-path", str(manifest)], evidence / "cargo-metadata", env=env)
    metadata = json.loads(metadata_text)
    native_sources = native_source_evidence(metadata, evidence)
    env["SOLANALIB_SDK_SOURCE_DIR"] = native_sources["sdk_package_root"]
    native_inputs = {str(path.relative_to(ROOT)): COMMON.digest(path)
                     for path in source_paths() if path.suffix != ".lean"}
    COMMON.run(["rustup", "run", COMMON.TOOLCHAIN, "cargo", "build", "--release", "--locked",
                "--manifest-path", str(manifest)], evidence / "native-build", env=env)
    binary = ROOT / ".lake/zk-verifier-native-sdk8/release/solanalib-zk-verifier-reference"
    native_binary_before = COMMON.digest(binary)
    backend = dalek_backend_output(Path(env["CARGO_TARGET_DIR"]))
    for lines in backend.values():
        if ('cargo:rustc-cfg=curve25519_dalek_backend="serial"' not in lines
                or 'cargo:rustc-cfg=curve25519_dalek_bits="64"' not in lines):
            raise RuntimeError("native Dalek build does not select the required serial/u64 profile")
    fixture_path = evidence / "cases.jsonl"
    if args.fixtures:
        shutil.copyfile(args.fixtures.resolve(), fixture_path)
    else:
        print(f"Generating 138 regressions + {args.campaign_cases} verifier cases + "
              f"{args.parser_cases} parser cases...", flush=True)
        begin = time.perf_counter()
        COMMON.run([str(binary), "campaign", str(fixture_path), str(REGRESSIONS),
                    str(args.seed), str(args.campaign_cases), str(args.parser_cases)],
                   evidence / "fixture-generation", env=env)
        timings["campaign_generation"] = round(time.perf_counter() - begin, 3)
    cases = read_jsonl(fixture_path.read_text(), "fixtures")
    validate_fixtures(cases)
    regressions = regression_coverage(cases)
    begin = time.perf_counter()
    first = COMMON.run([str(binary), "observe", str(fixture_path)],
                       evidence / "native-first", env=env)
    second = COMMON.run([str(binary), "observe", str(fixture_path)],
                        evidence / "native-second", env=env)
    if first != second:
        raise RuntimeError("repeated SDK observations disagree on the frozen fixture")
    native = read_jsonl(first, "native SDK observations")
    COMMON.compare("native case IDs", {key: None for key in native}, {key: None for key in cases})
    coverage = require_coverage(cases, native)
    inventory = campaign_report(cases, native)
    if not args.fixtures and (inventory["verifier_cases"] != 138 + args.campaign_cases
                             or inventory["parser_cases"] != args.parser_cases):
        raise RuntimeError("native entry-stage counts differ from the requested campaign")
    timings["native_observations_twice"] = round(time.perf_counter() - begin, 3)
    print(f"Native observations complete: {inventory['verifier_cases']} verifier cases, "
          f"{inventory['parser_cases']} parser cases.", flush=True)
    seed_reproduction = None
    if args.check_seed:
        print("Checking the seeded design with fresh native constructor sampling...", flush=True)
        begin = time.perf_counter()
        seed_reproduction = check_seed_reproduction(args, cases, inventory, binary, evidence, env)
        timings["seed_reproduction"] = round(time.perf_counter() - begin, 3)

    inputs = {str(path.relative_to(ROOT)): COMMON.digest(path) for path in source_paths()}
    COMMON.run(["lake", "--wfail", "build", "solanalib-zk-verifier-replay"],
               evidence / "lean-build")
    executable = ROOT / ".lake/build/bin/solanalib-zk-verifier-replay"
    lean_binary_before = COMMON.digest(executable)
    compiled = COMMON.compiled_snapshot(HERE / "SolanalibTest/Conformance/ZkVerifiersMain.lean",
                                        executable)
    begin = time.perf_counter()
    lean_text, replay_workers = run_lean(cases, fixture_path, executable, evidence, args.workers)
    timings["lean_replay_wall"] = round(time.perf_counter() - begin, 3)
    lean_path = evidence / "lean-observations.jsonl"
    lean_path.write_text(lean_text)
    lean = read_jsonl(lean_text, "Lean observations")
    validate_lean(cases, lean)
    COMMON.compare("verifier results", result_map(lean), result_map(native))
    begin = time.perf_counter()
    replay = read_jsonl(COMMON.run([str(binary), "replay", str(fixture_path), str(lean_path)],
                                  evidence / "merlin-replay", env=env), "Merlin replay")
    COMMON.compare("Merlin final states", state_map(replay), state_map(native))
    controls = negative_controls(cases, native, lean, binary, fixture_path, evidence, env)
    timings["merlin_replay_and_controls"] = round(time.perf_counter() - begin, 3)
    ordinary_host = None
    if args.host_replay:
        print("Replaying frozen inputs through ordinary host Dalek dispatch...", flush=True)
        begin = time.perf_counter()
        ordinary_host = host_replay(native, binary.name, fixture_path, lean_path, evidence, env)
        timings["ordinary_host_build_and_replay"] = round(time.perf_counter() - begin, 3)
    final_inputs = {str(path.relative_to(ROOT)): COMMON.digest(path) for path in source_paths()}
    if inputs != final_inputs:
        raise RuntimeError("comparison sources changed during execution; evidence must be rerun")
    if any(final_inputs[path] != digest for path, digest in native_inputs.items()):
        raise RuntimeError("native comparison sources changed during build/execution")
    if native_source_evidence(metadata, evidence) != native_sources:
        raise RuntimeError("pinned SDK inputs changed during build/execution")
    if COMMON.digest(binary) != native_binary_before or COMMON.digest(executable) != lean_binary_before:
        raise RuntimeError("native or Lean executable changed during comparison")
    COMMON.require_unchanged("compiled Lean inputs", compiled, COMMON.compiled_snapshot(
        HERE / "SolanalibTest/Conformance/ZkVerifiersMain.lean", executable))
    (evidence / "Cargo.lock").write_bytes((HERE / "rust-verifiers/Cargo.lock").read_bytes())
    compiler = COMMON.run(["rustup", "run", COMMON.TOOLCHAIN, "rustc", "-vV"],
                          evidence / "rustc-version")
    lean_version = COMMON.run(["lake", "env", "lean", "--version"], evidence / "lean-version")
    result = {
        "status": "passed", "cases": len(cases), "families": coverage,
        "regressions": regressions, "campaign_inventory": inventory,
        "seed_reproduction": seed_reproduction,
        "transcript_inventory": transcript_inventory(cases, lean),
        "campaign_generation": None if args.fixtures else {
            "seed": args.seed, "verifier_cases": args.campaign_cases,
            "parser_cases": args.parser_cases,
            "rng": "rand 0.8.6 StdRng for fixture design; unchanged SDK OsRng for proof nonces",
        },
        "replay_workers": replay_workers,
        "timings_seconds": dict(timings, total_wall=round(time.perf_counter() - started, 3)),
        "native_runs": 2, "negative_controls": controls,
        "sdk_revision": SDK_REVISION, "solana_zk_sdk": SDK_VERSION,
        "curve25519_dalek": "4.1.3", "merlin": "3.0.0",
        "agave_package_reference": native_sources["agave_package_reference"],
        "harness_only_packages": native_sources["harness_only_packages"],
        "ordinary_host_replay": ordinary_host,
        "repository_locked_dalek": native_sources["repository_locked_dalek"],
        "native_entry_binding": native_sources["entry_binding"],
        "dependency_profile": native_sources["dependency_profile"],
        "toolchain": COMMON.TOOLCHAIN, "rustflags": COMMON.RUSTFLAGS,
        "serial_backend_build_output": backend,
        "rustc": compiler.strip(), "lean": lean_version.strip(),
        "binaries": {"native": COMMON.digest(binary), "lean": COMMON.digest(executable)},
        "lean_toolchain_sha256": COMMON.digest(ROOT / "lean-toolchain"),
        "lake_manifest_sha256": COMMON.digest(ROOT / "lake-manifest.json"),
        "sources": inputs,
        "compiled_lean_inputs": compiled,
        "artifacts": {p.relative_to(evidence).as_posix(): COMMON.digest(p)
                      for p in sorted(evidence.rglob("*")) if p.is_file()},
        "boundary": {
            "scope": "Finite comparisons of all nine verifier results/errors and "
                     "transcript effects against unchanged pinned SDK source bodies through "
                     "a private-module test entry binding, with actual Merlin.",
            "independent_reference": "The actual SDK source method computes the reference "
                                     "result and final transcript probe. A separate "
                                     "transcript-prefix recorder supplies the challenge "
                                     "tape only; neither it nor coverage tags supplies "
                                     "an expected verifier result to Lean. Native probes "
                                     "independently check the resulting replay path.",
            "input_profile": "Public points and G/H are reconstructed from valid canonical "
                             "Ristretto encodings. Every call reaching a verifier has canonical scalar fields. "
                             "Compressed announcements remain raw bytes, including identity "
                             "and malformed encodings. Fixtures include actual constructor "
                             "outputs, source-formula proofs with prescribed randomness, "
                             "and single/multiple-field mutations. Noncanonical scalar bytes and "
                             "wrong proof lengths are counted separately as parser-stage failures. "
                             "Arbitrary raw coordinate states are outside this verifier corpus.",
            "transcript": "Lean consumes recorded challenge bytes; every event is replayed "
                          "through actual Merlin, checking challenge outputs and a 32-byte "
                          "final probe. This is not a formal Merlin implementation or "
                          "a proof that finite transcript probes establish state equality.",
            "generators": "Fixture G and H encodings come from the native SDK constants; "
                          "hash-to-group construction is outside the direct Lean input model.",
            "parser_and_prover": "The native SDK from_bytes methods supply parser observations. "
                                 "The Lean test adapter checks source widths and calls the existing "
                                 "direct canonical scalar decoder; this adds no formal SDK proof-parser "
                                 "theorem. Random sampling, constructors and zero-knowledge security "
                                 "are not formalized. Seeded design does not replace SDK OsRng; "
                                 "exact replay requires the recorded fixture bytes.",
            "combined_identity": "Actual Merlin batch challenges are not overridden. "
                                 "Forcing nonzero component commitments to cancel at the "
                                 "Fiat-Shamir challenge requires a fixed-point/preimage "
                                 "search; that case is covered by formal/provider results, "
                                 "not claimed as a native-Merlin fixture here.",
            "execution": "The proved Dalek operation profile is serial u64. Optional ordinary-host "
                         "replay adds finite returned-value comparisons, not a proof of another "
                         "backend. Timing, memory erasure and allocation failures remain outside scope.",
        },
    }
    (evidence / "manifest.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"Passed {inventory['verifier_cases']} verifier cases + {inventory['parser_cases']} "
          f"separate parser cases across nine native SDK families and direct Lean; "
          f"two native runs, Merlin transcript replay and {len(controls)} negative controls.")
    print(evidence)


if __name__ == "__main__":
    main()
