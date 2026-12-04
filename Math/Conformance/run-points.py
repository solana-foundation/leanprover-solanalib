#!/usr/bin/env python3
"""Compare direct Ristretto operations with pinned serial Dalek and affine arithmetic."""

import argparse
from collections import Counter
import importlib.util
import json
from pathlib import Path
import random
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
HELPERS = importlib.util.spec_from_file_location("scalar_comparison", HERE / "run-scalars.py")
COMMON = importlib.util.module_from_spec(HELPERS)
HELPERS.loader.exec_module(COMMON)
PRIME = 2**255 - 19
ORDER = COMMON.ORDER
D = -121665 * pow(121666, -1, PRIME) % PRIME
SQRT_M1 = pow(2, (PRIME - 1) // 4, PRIME)
INVSQRT_AMINUSD = 54469307008909316920995813868745141605393597292927456921205312896311721017578
BASE = "e2f2ae0a6abc4e71a884a961c500515f58e30b6aa582dd8db6a65945e08d2d76"
REPLAY_SOURCE = HERE / "SolanalibTest/Conformance/ZkPointsMain.lean"
REPLAY_EXE = "solanalib-zk-point-replay"
CAMPAIGN_VERSION = 1


def inverse_root(value):
    """Independent field inversion followed by the p=5 mod 8 square-root formula."""
    value %= PRIME
    if value == 0:
        return None
    target = pow(value, -1, PRIME)
    root = pow(target, (PRIME + 3) // 8, PRIME)
    if root * root % PRIME != target:
        root = root * SQRT_M1 % PRIME
    if root * root % PRIME != target:
        return None
    return -root % PRIME if root % 2 else root


def decode_point(encoded):
    """Canonical Ristretto decoding in the prime field, without limbs or addition chains."""
    s = int.from_bytes(bytes.fromhex(encoded), "little")
    if s >= PRIME or s % 2:
        return None
    ss = s * s % PRIME
    u1, u2 = (1 - ss) % PRIME, (1 + ss) % PRIME
    v = (-D * u1 * u1 - u2 * u2) % PRIME
    inverse = inverse_root(v * u2 * u2)
    if inverse is None:
        return None
    dx = inverse * u2 % PRIME
    x = 2 * s * dx % PRIME
    if x % 2:
        x = -x % PRIME
    y = u1 * inverse * dx * v % PRIME
    if x * y % PRIME % 2 or y == 0:
        return None
    return x, y


def add_points(left, right):
    """Affine complete Edwards addition, independent of source coordinate conversions."""
    x, y = left
    u, v = right
    product = D * x * u * y * v % PRIME
    return ((x * v + y * u) * pow(1 + product, -1, PRIME) % PRIME,
            (y * v + x * u) * pow(1 - product, -1, PRIME) % PRIME)


def multiply(scalar, point):
    """Independent binary multiplication for expected values; the Lean model uses Straus."""
    result = (0, 1)
    while scalar:
        if scalar % 2:
            result = add_points(result, point)
        scalar //= 2
        point = add_points(point, point)
    return result


def observe(point):
    """Affine Ristretto encoding and the quotient identity criterion."""
    if point is None:
        return "none"
    x, y = point
    t = x * y % PRIME
    u1 = (1 + y) * (1 - y) % PRIME
    u2 = t
    argument = u1 * u2 * u2 % PRIME
    inverse = inverse_root(argument)
    if inverse is None:
        assert argument == 0
        inverse = 0
    i1, i2 = inverse * u1 % PRIME, inverse * u2 % PRIME
    z_inverse = i1 * i2 * t % PRIME
    denominator = i2
    if t * z_inverse % PRIME % 2:
        x, y = y * SQRT_M1 % PRIME, x * SQRT_M1 % PRIME
        denominator = i1 * INVSQRT_AMINUSD % PRIME
    if x * z_inverse % PRIME % 2:
        y = -y % PRIME
    s = denominator * (1 - y) % PRIME
    if s % 2:
        s = -s % PRIME
    identity = point[0] == 0 or point[1] == 0
    return COMMON.encode(s) + ("|1" if identity else "|0")


def fixtures(random_cases):
    """Boundary encodings, rejected encodings, scalar carry boundaries and cancellation."""
    assert SQRT_M1 * SQRT_M1 % PRIME == PRIME - 1
    assert INVSQRT_AMINUSD**2 * (-1 - D) % PRIME == 1
    base = decode_point(BASE)
    assert base is not None and observe(base) == BASE + "|0"
    rng = random.Random(0xDA1E2022)
    points = [observe(multiply(k, base)).split("|")[0] for k in range(17)]
    encodings = [COMMON.encode(k) for k in range(32)] + points
    encodings += [COMMON.encode(k) for k in
                  [PRIME - 2, PRIME - 1, PRIME, PRIME + 1, 2**255 - 1, 2**255, 2**256 - 1]]
    encodings += [COMMON.encode(rng.getrandbits(256)) for _ in range(random_cases)]
    rows = [(f"decode-{i}", "decode", value, "-", observe(decode_point(value)))
            for i, value in enumerate(encodings)]
    scalars = [0, 1, 2, 15, 16, 17, 31, 32, ORDER - 1, ORDER, ORDER + 1,
               2**59 - 1, 2**63 - 1, 2**64 - 1, 2**127 - 1, 2**191 - 1,
               2**251 - 1, 2**255 - 1, 2**256 - 1]
    scalars += [rng.getrandbits(256) for _ in range(random_cases)]
    for index, scalar in enumerate(scalars):
        weights = [scalar, scalars[(index + 5) % len(scalars)],
                   scalars[(index + 11) % len(scalars)]]
        encoded = [points[(index + shift) % len(points)] for shift in [0, 4, 13]]
        result = (0, 1)
        for weight, point in zip(weights, encoded):
            result = add_points(result, multiply(weight % ORDER, decode_point(point)))
        rows.append((f"msm-{index}", "msm", ",".join(map(COMMON.encode, weights)),
                     ",".join(encoded), observe(result)))
        cancel = [scalar, 1, -(scalar + 1) % ORDER]
        rows.append((f"cancel-{index}", "msm", ",".join(map(COMMON.encode, cancel)),
                     ",".join([BASE] * 3), COMMON.encode(0) + "|1"))
    for index in range(3):
        invalid = [BASE] * 3
        invalid[index] = COMMON.encode(PRIME)
        rows.append((f"invalid-msm-{index}", "msm", ",".join([COMMON.encode(1)] * 3),
                     ",".join(invalid), "none"))
    return rows


def encoding_class(encoded):
    """Describe the mathematical decoding branch without reading a native observation."""
    s = int.from_bytes(bytes.fromhex(encoded), "little")
    if s >= PRIME:
        return "noncanonical-field"
    if s % 2:
        return "negative-field"
    ss = s * s % PRIME
    u1, u2 = (1 - ss) % PRIME, (1 + ss) % PRIME
    v = (-D * u1 * u1 - u2 * u2) % PRIME
    inverse = inverse_root(v * u2 * u2)
    if inverse is None:
        return "zero-inverse" if v * u2 * u2 % PRIME == 0 else "nonsquare"
    dx = inverse * u2 % PRIME
    x = 2 * s * dx % PRIME
    if x % 2:
        x = -x % PRIME
    y = u1 * inverse * dx * v % PRIME
    if x * y % PRIME % 2:
        return "negative-product"
    if y == 0:
        return "zero-y"
    return "identity" if x == 0 else "valid-nonidentity"


def encoding_boundaries():
    """Compressed field bytes spanning 51-bit limbs, machine words and canonical limits."""
    maximum = 2**256 - 1
    values = set(range(33)) | {maximum, maximum - 1}
    positions = set(range(0, 257, 8)) | set(range(0, 256, 51))
    positions |= {50, 51, 52, 63, 64, 65, 101, 102, 103, 127, 128, 129,
                  152, 153, 154, 191, 192, 193, 203, 204, 205, 254, 255, 256}
    for bit in positions:
        values.update(2**bit + delta for delta in [-2, -1, 0, 1, 2]
                      if 0 <= 2**bit + delta <= maximum)
    values.update(PRIME + delta for delta in range(-33, 34))
    values.update(int.from_bytes(bytes([byte]) * 32, "little")
                  for byte in [0x33, 0x55, 0x7f, 0x80, 0xaa, 0xcc])
    values.add(int.from_bytes(bytes(range(32)), "little"))
    values.add(int.from_bytes(bytes(reversed(range(32))), "little"))
    return sorted(values)


def campaign_fixtures(case_count, seed):
    """Independently construct valid points, malformed bytes and three-term MSM inputs."""
    if case_count == 0:
        return [], {"version": CAMPAIGN_VERSION, "seed": seed, "random_cases": 0,
                    "boundary_cases": 0, "input_profiles": {}, "decode_branches": {}}
    rng = random.Random(seed)
    base = decode_point(BASE)
    assert base is not None
    # Fixed-base binary powers are computed by affine addition, not a Dalek window/table.
    powers = [base]
    for _ in range(252):
        powers.append(add_points(powers[-1], powers[-1]))

    def base_multiple(value):
        scalar = value % ORDER
        result, bit = (0, 1), 0
        while scalar:
            if scalar & 1:
                result = add_points(result, powers[bit])
            scalar >>= 1
            bit += 1
        return result

    def encoded_multiple(value):
        return observe(base_multiple(value)).split("|")[0]

    rows, profiles, branches = [], Counter(), Counter()
    crosschecks = 0

    def append_decode(identity, encoded, profile, known=None):
        point = decode_point(encoded)
        expected = observe(point)
        branch = encoding_class(encoded)
        assert (point is None) == (branch not in ["identity", "valid-nonidentity"])
        if known is not None:
            assert expected == known
        rows.append((identity, "decode", encoded, "-", expected))
        profiles[profile] += 1
        branches[branch] += 1

    def append_msm(identity, weights, multiples, profile, verify_affine=False):
        nonlocal crosschecks
        encoded = [encoded_multiple(value) for value in multiples]
        total = sum(weight * value for weight, value in zip(weights, multiples)) % ORDER
        expected = observe(base_multiple(total))
        if verify_affine:
            direct = (0, 1)
            for weight, point in zip(weights, encoded):
                direct = add_points(direct, multiply(weight % ORDER, decode_point(point)))
            assert observe(direct) == expected
            crosschecks += 1
        rows.append((identity, "msm", ",".join(map(COMMON.encode, weights)),
                     ",".join(encoded), expected))
        profiles[profile] += 1

    for index, value in enumerate(encoding_boundaries()):
        append_decode(f"boundary-encoding-{index}", COMMON.encode(value), "encoding-boundary")
    values = COMMON.boundary_values(256)
    for index, value in enumerate(values):
        encoded = encoded_multiple(value)
        append_decode(f"boundary-constructed-{index}", encoded, "constructed-boundary",
                      encoded + ("|1" if value % ORDER == 0 else "|0"))
        weights = [value, 2**256 - 1 - value, ORDER - 1]
        multiples = [index % 17, (index + 3) % 19, (index + 11) % 23]
        append_msm(f"boundary-msm-{index}", weights, multiples, "msm-scalar-boundary",
                   verify_affine=index % 64 == 0)
    boundary_count = len(rows)
    for index in range(case_count):
        mode = index % 16
        identity = f"campaign-{index:08d}"
        if mode in [0, 1, 7]:
            scalar, profile = COMMON.sample_integer(rng, 256, (index // 16) % 7)
            if mode != 1:
                scalar, profile = rng.randrange(ORDER), "uniform"
            encoded = encoded_multiple(scalar)
            append_decode(identity, encoded, f"constructed-{profile}",
                          encoded + ("|1" if scalar % ORDER == 0 else "|0"))
        elif mode in [2, 13]:
            append_decode(identity, COMMON.encode(rng.getrandbits(256)), "raw-uniform")
        elif mode == 3:
            append_decode(identity, COMMON.encode(2 * rng.randrange((PRIME + 1) // 2)),
                          "canonical-even-field")
        elif mode == 4:
            append_decode(identity, COMMON.encode(2 * rng.randrange(PRIME // 2) + 1),
                          "canonical-odd-field")
        elif mode == 5:
            append_decode(identity, COMMON.encode(rng.getrandbits(255) | (1 << 255)),
                          "high-bit-noncanonical")
        elif mode == 6:
            encoded = encoded_multiple(rng.randrange(ORDER))
            value = int.from_bytes(bytes.fromhex(encoded), "little") ^ (1 << rng.randrange(256))
            append_decode(identity, COMMON.encode(value), "mutated-constructed")
        elif mode == 14:
            value, profile = COMMON.sample_integer(rng, 256, 1 + (index // 16) % 6)
            append_decode(identity, COMMON.encode(value), f"raw-{profile}")
        else:
            weights = [rng.getrandbits(256) for _ in range(3)]
            multiples = [rng.randrange(ORDER) for _ in range(3)]
            if mode == 8:
                profile = "msm-independent-raw-scalars"
            elif mode == 9:
                weights = [rng.randrange(ORDER) for _ in range(3)]
                profile = "msm-independent-canonical-scalars"
            elif mode == 10:
                weights[2] = -(weights[0] + weights[1]) % ORDER
                multiples = [multiples[0]] * 3
                profile = "msm-cancellation"
            elif mode == 11:
                active = rng.randrange(3)
                weights = [weight if slot == active else 0 for slot, weight in enumerate(weights)]
                profile = f"msm-single-active-{active}"
            elif mode == 12:
                invalid_slot = rng.randrange(3)
                encoded = [encoded_multiple(value) for value in multiples]
                invalid = rng.getrandbits(255) | (1 << 255)
                encoded[invalid_slot] = COMMON.encode(invalid)
                weights[invalid_slot] = 0
                rows.append((identity, "msm", ",".join(map(COMMON.encode, weights)),
                             ",".join(encoded), "none"))
                profiles[f"msm-invalid-point-zero-weight-{invalid_slot}"] += 1
                continue
            else:
                weights = [0, 0, 0]
                profile = "msm-all-zero"
            append_msm(identity, weights, multiples, profile, verify_affine=index % 257 == 0)
    return rows, {"version": CAMPAIGN_VERSION, "seed": seed, "random_cases": case_count,
                  "boundary_cases": boundary_count,
                  "input_profiles": dict(sorted(profiles.items())),
                  "decode_branches": dict(sorted(branches.items())),
                  "direct_affine_msm_crosschecks": crosschecks,
                  "constructed_points": "public encodings of independent affine base multiples",
                  "coordinate_boundaries": "compressed field bytes at 51-bit limb and byte carries"}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence-dir", type=Path, required=True)
    parser.add_argument("--random-cases", type=int, default=64,
                        help="unchanged legacy corpus size (fixed seed 0xDA1E2022)")
    parser.add_argument("--campaign-cases", type=int, default=0,
                        help="extra independently generated rows, plus explicit boundary coverage")
    parser.add_argument("--seed", type=lambda text: int(text, 0), default=0x901A72022,
                        help="campaign seed as a decimal or 0x-prefixed integer")
    args = parser.parse_args()
    if args.random_cases < 0 or args.campaign_cases < 0:
        parser.error("case counts must be nonnegative")
    started = time.perf_counter()
    evidence = args.evidence_dir.resolve()
    evidence.mkdir(parents=True, exist_ok=False)
    manifest = HERE / "rust-points/Cargo.toml"
    source_paths = COMMON.implementation_sources(REPLAY_SOURCE) + [
        HERE / "run-points.py", HERE / "run-scalars.py", manifest, HERE / "rust-points/src/main.rs",
        ROOT / "lakefile.lean", ROOT / "lean-toolchain", ROOT / "lake-manifest.json"]
    source_hashes = COMMON.source_snapshot(source_paths)
    baseline = fixtures(args.random_cases)
    baseline_path = evidence / "baseline.tsv"
    baseline_path.write_text(COMMON.fixture_text(baseline))
    campaign, coverage = campaign_fixtures(args.campaign_cases, args.seed)
    campaign_path = evidence / "campaign.tsv"
    campaign_path.write_text(COMMON.fixture_text(campaign))
    rows = baseline + campaign
    generation_seconds = time.perf_counter() - started
    print(f"Generated {len(baseline)} legacy and {len(campaign)} campaign point cases "
          f"in {generation_seconds:.2f}s; seed={args.seed}.", flush=True)
    mutated = (baseline[0][0], "decode", BASE, "-", baseline[0][4])
    result = COMMON.execute_comparison(
        evidence, rows, source_paths, REPLAY_SOURCE, REPLAY_EXE, manifest,
        ROOT / ".lake/zk-point-native", "solanalib-zk-point-reference", mutated, BASE + "|0",
        source_hashes)
    result["baseline"] = {"cases": len(baseline), "random_cases": args.random_cases,
                          "seed": 0xDA1E2022, "fixture_sha256": COMMON.digest(baseline_path)}
    result["campaign"] = dict(coverage, fixture_sha256=COMMON.digest(campaign_path))
    result["seconds"] = {"fixture_generation": generation_seconds,
                         "total": time.perf_counter() - started}
    def outcome(row):
        value = "rejected" if row[4] == "none" else "identity" if row[4].endswith("|1") else "point"
        return f"{row[1]}:{value}"

    result["results"] = dict(sorted(Counter(map(outcome, rows)).items()))
    result["distinct_operation_inputs"] = len({row[1:4] for row in rows})
    result["artifacts"] = {path.name: COMMON.digest(path) for path in sorted(evidence.iterdir())
                           if path.is_file()}
    result["boundary"] = (
        "Finite returned-value comparison of decoding, compression, identity and three-term MSM. "
        "The oracle uses prime-field integers and independent affine Edwards arithmetic. "
        "Native points come from public compressed encodings; malformed encoding inputs are "
        "tested, but no private invalid coordinates or unsupported stored Scalars are fabricated. "
        "Coordinate-boundary coverage concerns compressed field encodings and actual public point "
        "arithmetic. No timing claim, authenticated source-call profile or general Rust proof.")
    (evidence / "manifest.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"Passed {len(rows)} Ristretto cases against Rust, Lean and affine arithmetic; "
          f"two native runs and {result['negative_controls']} rejected controls.")
    print(evidence)


if __name__ == "__main__":
    main()
