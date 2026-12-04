#!/usr/bin/env python3
"""Compare the extended direct point algorithms with pinned native Dalek and affine arithmetic."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from functools import lru_cache
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import random
import re
import shutil
import tarfile
import time
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SPEC = importlib.util.spec_from_file_location("point_comparison", HERE / "run-points.py")
AFFINE = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(AFFINE)
COMMON = AFFINE.COMMON
ORDER = COMMON.ORDER
PRIME = AFFINE.PRIME
BASE = AFFINE.BASE
IDENTITY = (0, 1)
MSM_LENGTHS = (0, 1, 3, 6, 10, 11, 12, 13, 14)
EXTRA_LENGTHS = (2, 4, 5, 7, 8, 9, 15, 16, 17, 31, 32, 33, 63, 64, 65,
                 127, 128, 129, 188, 189, 190, 191, 192, 255, 256, 257)
RADIX = 2**51
REPLAY_MODULE = "SolanalibTest.Conformance.ZkExtendedPointsMain"
REPLAY = HERE / (REPLAY_MODULE.replace(".", "/") + ".lean")
REPLAY_EXE = "solanalib-zk-extended-point-replay"
DALEK_REVISION = "5312a0311ec40df95be953eacfa8a11b9a34bc54"


def homogeneous_add(left, right):
    """Complete homogeneous Edwards addition in the prime field, without source limbs/Niels."""
    x, y, z = left
    u, v, w = right
    a = z * w % PRIME
    b = a * a % PRIME
    c, d = x * u % PRIME, y * v % PRIME
    e = AFFINE.D * c * d % PRIME
    f, g = (b - e) % PRIME, (b + e) % PRIME
    return (a * f * ((x + y) * (u + v) - c - d) % PRIME,
            a * g * (d + c) % PRIME, f * g % PRIME)


@lru_cache(maxsize=65536)
def multiply(weight, point):
    """Independent binary multiplication; one final inversion makes large corpora practical."""
    result, power = (0, 1, 1), (*point, 1)
    while weight:
        if weight & 1:
            result = homogeneous_add(result, power)
        power = homogeneous_add(power, power)
        weight >>= 1
    inverse = pow(result[2], -1, PRIME)
    return result[0] * inverse % PRIME, result[1] * inverse % PRIME


def negate(point):
    """Affine Edwards negation without invoking either source representation."""
    return -point[0] % PRIME, point[1]


@lru_cache(maxsize=None)
def recipe_point(recipe):
    """Interpret recipes in independent prime-field arithmetic, preserving Edwards torsion."""
    fields = recipe.split("/")
    if fields[0] == "r":
        return raw_affine(fields[1])
    if fields[0] in ["q", "qr"]:
        value = (AFFINE.decode_point(fields[1]) if fields[0] == "q"
                 else raw_affine(fields[1]))
        assert value is not None
        for operation in fields[2:]:
            kind, argument = operation.split(":")
            if kind in ["m", "r"]:
                weight = int.from_bytes(bytes.fromhex(argument), "little")
                value = multiply(scalar_value("canonical" if kind == "m" else "reduce", weight), value)
            else:
                other = AFFINE.decode_point(argument)
                assert kind in ["a", "s"] and other is not None
                value = AFFINE.add_points(value, other if kind == "a" else negate(other))
        return value
    first = AFFINE.decode_point(fields[1])
    assert first is not None
    if fields[0] == "d" and len(fields) == 2:
        return first
    if fields[0] == "t" and len(fields) == 2:
        return AFFINE.add_points(multiply(ORDER - 1, first), first)
    if fields[0] == "m" and len(fields) == 3:
        value = int.from_bytes(bytes.fromhex(fields[2]), "little")
        assert value < ORDER
        return multiply(value, first)
    second = AFFINE.decode_point(fields[2])
    assert second is not None
    if fields[0] == "a" and len(fields) == 3:
        return AFFINE.add_points(first, second)
    if fields[0] == "s" and len(fields) == 3:
        return AFFINE.add_points(first, negate(second))
    raise ValueError(f"invalid fixture recipe: {recipe}")


def scalar_value(mode, value):
    """The canonical decoder and reducing constructor have different input domains."""
    if mode == "canonical":
        assert 0 <= value < ORDER
        return value
    assert mode == "reduce" and 0 <= value < 2**256
    return value % ORDER


def point_encoding(point):
    return AFFINE.observe(point).split("|")[0]


def basic_fixtures(random_cases, seed):
    """Length, digit/carry, cancellation, zero and source-constructed representation cases."""
    rng = random.Random(seed)
    base = AFFINE.decode_point(BASE)
    assert base is not None
    encodings = [point_encoding(multiply(k, base)) for k in range(17)]
    encodings += [point_encoding(multiply(rng.randrange(ORDER), base))
                  for _ in range(random_cases)]
    recipes = ["d/" + encoded for encoded in encodings]
    recipes += [
        f"a/{BASE}/{BASE}", f"s/{BASE}/{BASE}", f"t/{BASE}",
        f"a/{BASE}/{point_encoding(negate(base))}",
        f"m/{BASE}/{COMMON.encode(ORDER - 1)}",
        f"m/{BASE}/{COMMON.encode(0)}",
        f"a/{encodings[5]}/{encodings[11]}",
        f"s/{encodings[13]}/{encodings[4]}",
    ]
    torsion = recipe_point(f"t/{BASE}")
    assert torsion != IDENTITY and AFFINE.observe(torsion) == COMMON.encode(0) + "|1"
    rows = []

    def point_row(label, operation, left, right, point):
        rows.append((label, operation, left, right, AFFINE.observe(point)))

    def msm_rows(label, mode, weights, point_recipes):
        assert len(weights) == len(point_recipes) < 190
        result = IDENTITY
        for weight, recipe in zip(weights, point_recipes):
            term = multiply(scalar_value(mode, weight), recipe_point(recipe))
            result = AFFINE.add_points(result, term)
        left = ",".join(COMMON.encode(weight) for weight in weights) or "-"
        right = ",".join(point_recipes) or "-"
        for algorithm in ["vt", "ct"]:
            point_row(f"{algorithm}-{label}", f"{algorithm}-{mode}", left, right, result)

    for index, recipe in enumerate(recipes):
        point_row(f"representation-{index}", "observe", recipe, "-", recipe_point(recipe))
        other = recipes[(index + 7) % len(recipes)]
        for operation, right in [("add", recipe_point(other)),
                                 ("sub", negate(recipe_point(other)))]:
            point_row(f"{operation}-mixed-{index}", operation, recipe, other,
                      AFFINE.add_points(recipe_point(recipe), right))
        point_row(f"sub-self-{index}", "sub", recipe, recipe, IDENTITY)
        point_row(f"add-identity-{index}", "add", recipe, f"t/{BASE}",
                  AFFINE.add_points(recipe_point(recipe), torsion))

    canonical = list(range(40)) + [63, 64, 65,
                 ORDER // 2, ORDER - 2, ORDER - 1]
    for bit in range(253):
        canonical.extend([2**bit - 1, 2**bit, 2**bit + 1])
    canonical += [rng.randrange(ORDER) for _ in range(random_cases)]
    canonical = list(dict.fromkeys(canonical))
    reducing = [ORDER, ORDER + 1, 2**253 - 1, 2**255 - 1, 2**255, 2**256 - 1,
                int.from_bytes(bytes([0x55] * 32), "little"),
                int.from_bytes(bytes([0xAA] * 32), "little")]
    reducing += [k * ORDER + offset for k in range(1, 16) for offset in [-1, 0, 1]]
    reducing += [2**bit + offset for bit in range(253, 256) for offset in [-1, 0, 1]]
    reducing += [rng.getrandbits(256) for _ in range(random_cases)]
    for mode, values in [("canonical", canonical), ("reduce", reducing)]:
        for index, value in enumerate(values):
            for suffix, recipe in [("base", f"d/{BASE}"),
                                   ("constructed", recipes[(index * 7) % len(recipes)])]:
                point_row(f"mul-{mode}-{index}-{suffix}", f"mul-{mode}",
                          COMMON.encode(value), recipe,
                          multiply(scalar_value(mode, value), recipe_point(recipe)))

    for size in [0, 1, 3]:
        msm_rows(f"length-boundary-{size}", "canonical", [ORDER - 1] * size,
                 [f"d/{BASE}"] * size)
    for size in MSM_LENGTHS:
        distinct = ["d/" + encodings[(index + 1) % len(encodings)] for index in range(size)]
        mixed = [recipes[(index * 7 + size) % len(recipes)] for index in range(size)]
        msm_rows(f"n{size}-all-zero", "canonical", [0] * size, mixed)
        msm_rows(f"n{size}-all-one", "canonical", [1] * size, distinct)
        msm_rows(f"n{size}-all-minus-one", "canonical", [ORDER - 1] * size, mixed)
        msm_rows(f"n{size}-identity-points", "canonical", [ORDER - 1] * size,
                 [f"t/{BASE}" if index % 2 else "d/" + encodings[0]
                  for index in range(size)])
        cancel = [1, ORDER - 1] * (size // 2) + ([0] if size % 2 else [])
        msm_rows(f"n{size}-repeated-cancellation", "canonical", cancel, [f"d/{BASE}"] * size)
        msm_rows(f"n{size}-digit-carries", "canonical",
                 [canonical[(index * 5 + size) % len(canonical)] for index in range(size)], mixed)
        msm_rows(f"n{size}-high-bit-reduction", "reduce",
                 [reducing[index % len(reducing)] for index in range(size)], distinct)
        for active in range(size):
            weights = [0] * size
            weights[active] = ORDER - 1 if active % 2 else 1
            msm_rows(f"n{size}-single-active-{active}", "canonical", weights, distinct)
        for index in range(random_cases):
            mode = "reduce" if index % 2 else "canonical"
            weights = [rng.getrandbits(256) if mode == "reduce" else rng.randrange(ORDER)
                       for _ in range(size)]
            # Explicit zero weights also occur in otherwise dense vectors.
            if size:
                weights[index % size] = 0
            selected = [recipes[rng.randrange(len(recipes))] for _ in range(size)]
            msm_rows(f"n{size}-random-{index}", mode, weights, selected)

    assert len({row[0] for row in rows}) == len(rows)
    return rows


def raw_affine(encoded):
    """Independently validate all extended relations and nonzero Z over F_p."""
    limbs = [int(value) for value in encoded.split(".")]
    assert len(limbs) == 20 and all(0 <= value < 2**53 for value in limbs)
    coordinates = [sum(limbs[5 * index + lane] * RADIX**lane for lane in range(5)) % PRIME
                   for index in range(4)]
    x, y, z, t = coordinates
    assert z != 0 and (x * y - z * t) % PRIME == 0
    assert (-x * x + y * y - z * z - AFFINE.D * t * t) % PRIME == 0
    inverse = pow(z, -1, PRIME)
    return x * inverse % PRIME, y * inverse % PRIME


def equivalent_limbs(value, variant, rng):
    """Add multiples of p and move radix carries without changing the field element."""
    integer = value + (variant % 4) * PRIME
    limbs = [(integer >> (51 * index)) % RADIX for index in range(4)]
    limbs.append(integer >> 204)
    for index in range(4):
        carry = (3 if variant == 7 else rng.randrange(4)) if variant >= 4 else 0
        if limbs[index + 1] >= carry and limbs[index] + carry * RADIX < 2**53:
            limbs[index] += carry * RADIX
            limbs[index + 1] -= carry
    assert all(0 <= limb < 2**53 for limb in limbs)
    assert sum(limb * RADIX**index for index, limb in enumerate(limbs)) % PRIME == value
    return limbs


def input_recipes(row):
    _, operation, left, right, _ = row
    if operation == "observe":
        return [left]
    if operation in ["add", "sub"]:
        return [left, right]
    if operation.startswith("mul-"):
        return [right]
    return [] if right == "-" else right.split(",")


def needs_binding(row):
    return row[1].startswith("straus-") or any(recipe.startswith(("r/", "qr/"))
                                              for recipe in input_recipes(row))


def fixtures(args):
    """Build a deterministic corpus and independently checked raw-representation catalog."""
    rows, raw_catalog = [], []
    base = AFFINE.decode_point(BASE)
    # Cross-check the faster independent reference against the existing affine reference.
    for point in [IDENTITY, base, recipe_point("t/" + BASE)]:
        for weight in [0, 1, 2, 7, 16, ORDER - 1]:
            assert multiply(weight, point) == AFFINE.multiply(weight, point)

    def emit(label, operation, left, right, point):
        rows.append((label, operation, left, right, AFFINE.observe(point)))

    def emit_msm(label, mode, weights, points, explicit=False):
        assert len(weights) == len(points)
        result = IDENTITY
        for weight, point in zip(weights, points):
            result = AFFINE.add_points(result, multiply(scalar_value(mode, weight), recipe_point(point)))
        algorithms = ["ct", "straus"] if explicit or len(points) >= 190 else ["ct", "vt"]
        left = ",".join(COMMON.encode(weight) for weight in weights) or "-"
        right = ",".join(points) or "-"
        for algorithm in algorithms:
            emit(f"{label}-{algorithm}", f"{algorithm}-{mode}", left, right, result)

    for seed_index, seed in enumerate(args.seeds):
        prefix = f"s{seed_index}"
        rows += [(f"{prefix}-{row[0]}", *row[1:]) for row in basic_fixtures(args.random_cases, seed)]
        rng = random.Random(seed ^ 0x53B17C00)
        encodings = [point_encoding(multiply(k, base)) for k in range(1, 17)]
        encodings += [point_encoding(multiply(rng.randrange(ORDER), base)) for _ in range(32)]
        raw_recipes = []
        for index in range(args.raw_cases):
            origin = ("t/" + BASE if index % 11 == 0 else "d/" + encodings[index % len(encodings)])
            affine = recipe_point(origin)
            scale = [1, PRIME - 1, RADIX, RADIX - 1, rng.randrange(1, PRIME)][index % 5]
            x, y = affine
            values = [x * scale % PRIME, y * scale % PRIME, scale, x * y * scale % PRIME]
            for variant in range(8):
                limbs = [limb for value in values for limb in equivalent_limbs(value, variant, rng)]
                encoded = ".".join(map(str, limbs))
                assert raw_affine(encoded) == affine
                recipe = "r/" + encoded
                raw_recipes.append(recipe)
                raw_catalog.append({"id": f"{prefix}-raw-{index}-{variant}", "recipe": recipe,
                    "origin": origin, "projective_scale": str(scale), "variant": variant,
                    "coordinates": [str(value) for value in values],
                    "limbs_at_least_2pow52": sum(limb >= 2**52 for limb in limbs),
                    "coordinates_with_limb_at_least_2pow52": sum(
                        any(limb >= 2**52 for limb in limbs[5 * lane:5 * lane + 5]) for lane in range(4)),
                    "maximum_limb": max(limbs), "validity": "independent prime-field checks passed",
                    "ristretto_lift": "projective scaling of the recorded decoded/public-operation origin"})
                label = f"{prefix}-raw-{index}-{variant}"
                emit(label + "-observe", "observe", recipe, "-", affine)
                other = "d/" + encodings[(index + variant + 3) % len(encodings)]
                emit(label + "-add", "add", recipe, other,
                     AFFINE.add_points(affine, recipe_point(other)))
                emit(label + "-sub", "sub", recipe, other,
                     AFFINE.add_points(affine, negate(recipe_point(other))))
                weight = [0, 1, ORDER - 1, rng.randrange(ORDER)][variant % 4]
                emit(label + "-mul", "mul-canonical", COMMON.encode(weight), recipe,
                     multiply(weight, affine))
                wide = [2**255, 2**256 - 1, rng.getrandbits(256)][variant % 3]
                emit(label + "-reduce", "mul-reduce", COMMON.encode(wide), recipe,
                     multiply(wide % ORDER, affine))

        for index in range(args.raw_cases):
            for size in [1, 3, 6, 10, 11, 12, 13, 14]:
                points = [raw_recipes[rng.randrange(len(raw_recipes))] for _ in range(size)]
                mode = "canonical" if index % 2 else "reduce"
                weights = [rng.randrange(ORDER) if mode == "canonical" else rng.getrandbits(256)
                           for _ in points]
                weights[index % size] = 0
                emit_msm(f"{prefix}-raw-msm-{index}-{size}", mode, weights, points)

        sequence_recipes = []
        for index in range(args.sequence_cases):
            raw = bool(raw_recipes) and index % 2 == 1
            start = (raw_recipes[index % len(raw_recipes)].split("/", 1)[1] if raw
                     else encodings[index % len(encodings)])
            operations = []
            previous = encodings[index % len(encodings)]
            for step in range(args.sequence_length):
                if step % 8 in [0, 1]:
                    if step % 8 == 0:
                        previous = encodings[rng.randrange(len(encodings))]
                    operation = ("a:" if step % 8 == 0 else "s:") + previous
                elif step % 8 in [2, 6]:
                    operation = "m:" + COMMON.encode([0, 1, ORDER - 1, rng.randrange(ORDER)][(step // 8 + index) % 4])
                elif step % 8 == 3:
                    operation = "r:" + COMMON.encode(rng.getrandbits(256))
                else:
                    operation = ("a:" if step % 2 else "s:") + encodings[rng.randrange(len(encodings))]
                operations.append(operation)
                if (step + 1) % 16 == 0 or step + 1 == args.sequence_length:
                    recipe = "/".join(["qr" if raw else "q", start, *operations])
                    sequence_recipes.append(recipe)
                    value = recipe_point(recipe)
                    label = f"{prefix}-sequence-{index}-{step + 1}"
                    emit(label + "-observe", "observe", recipe, "-", value)
                    other = "d/" + encodings[(index + step) % len(encodings)]
                    emit(label + "-add", "add", recipe, other, AFFINE.add_points(value, recipe_point(other)))
                    emit(label + "-sub", "sub", recipe, other,
                         AFFINE.add_points(value, negate(recipe_point(other))))
                    weight = rng.randrange(ORDER)
                    emit(label + "-mul", "mul-canonical", COMMON.encode(weight), recipe,
                         multiply(weight, value))
                    wide = rng.getrandbits(256)
                    emit(label + "-reduce", "mul-reduce", COMMON.encode(wide), recipe,
                         multiply(wide % ORDER, value))
        for size in MSM_LENGTHS[1:]:
            if sequence_recipes:
                points = [sequence_recipes[(index * 7 + size) % len(sequence_recipes)] for index in range(size)]
                emit_msm(f"{prefix}-sequence-msm-{size}", "canonical",
                         [rng.randrange(ORDER) for _ in points], points)

        for size in (*MSM_LENGTHS, *EXTRA_LENGTHS):
            points = ["d/" + encodings[index % len(encodings)] for index in range(size)]
            weights = [rng.randrange(ORDER) for _ in points]
            emit_msm(f"{prefix}-extra-{size}-dense", "canonical", weights, points, explicit=True)
            if size < 190:
                emit_msm(f"{prefix}-extra-{size}-public", "canonical", weights, points)
            cancellation = [1, ORDER - 1] * (size // 2) + ([0] if size % 2 else [])
            repeated = ([raw_recipes[-1]] if raw_recipes else ["d/" + BASE]) * size
            emit_msm(f"{prefix}-extra-{size}-cancel", "canonical", cancellation, repeated, explicit=True)
            # Test the reducing constructor before the same explicit source algorithm,
            # including full-width bytes, multiples of the order and zero weights.
            wide = [0, ORDER - 1, ORDER, ORDER + 1, 2**255, 2**256 - 1]
            reducing = [rng.getrandbits(256) if index % 7 == 6 else wide[index % len(wide)]
                        for index in range(size)]
            mixed = [repeated[index] if index % 2 else points[index] for index in range(size)]
            emit_msm(f"{prefix}-extra-{size}-reduction", "reduce", reducing, mixed, explicit=True)
        for index in range(args.random_cases // 4):
            size = rng.randrange(0, args.max_explicit_length + 1)
            pool = raw_recipes if raw_recipes and index % 2 else ["d/" + encoded for encoded in encodings]
            points = [pool[rng.randrange(len(pool))] for _ in range(size)]
            mode = "reduce" if index % 4 in [1, 2] else "canonical"
            weights = [rng.getrandbits(256) if mode == "reduce" else rng.randrange(ORDER)
                       for _ in points]
            if size:
                weights[index % size] = 0
            emit_msm(f"{prefix}-arbitrary-{index}-{size}", mode, weights, points, explicit=True)

    unique = {}
    for row in rows:
        unique.setdefault(row[1:4], row)
    deduplicated = list(unique.values())
    assert len({row[0] for row in deduplicated}) == len(deduplicated)
    unique_raw = {item["recipe"]: item for item in reversed(raw_catalog)}
    return deduplicated, list(unique_raw.values()), len(rows) - len(deduplicated)


def implementation_sources():
    """Collect transitive direct-model imports of the replay, excluding unrelated mathematics."""
    pending = [REPLAY]
    paths = set()
    while pending:
        path = pending.pop()
        if path in paths:
            continue
        paths.add(path)
        for module in re.findall(r"^(?:public )?import (Solanalib\.Specs\.[\w.]+)",
                                 path.read_text(), re.MULTILINE):
            imported = COMMON.specification_source(module)
            pending.append(imported)
    return sorted(paths)


def native_sources(metadata, lock_path, evidence):
    """Check the exact registry sources against their packaged checksums and retain identities."""
    result = {}
    lock = tomllib.loads(lock_path.read_text())
    expected = {"curve25519-dalek": "4.1.3", "subtle": "2.6.1"}
    for name, version in expected.items():
        matches = [package for package in metadata["packages"] if package["name"] == name]
        assert len(matches) == 1 and matches[0]["version"] == version
        package = matches[0]
        directory = Path(package["manifest_path"]).parent
        locked = next(entry for entry in lock["package"]
                      if entry["name"] == name and entry["version"] == version)
        archive = directory.parents[2] / "cache" / directory.parent.name / f"{name}-{version}.crate"
        if COMMON.digest(archive) != locked["checksum"]:
            raise RuntimeError(f"native package archive does not match Cargo.lock: {name}")
        observed = {}
        with tarfile.open(archive, "r:gz") as contents:
            for member in contents.getmembers():
                if not member.isfile():
                    continue
                prefix, relative = member.name.split("/", 1)
                assert prefix == f"{name}-{version}"
                checksum = hashlib.sha256(contents.extractfile(member).read()).hexdigest()
                actual = COMMON.digest(directory / relative)
                if actual != checksum:
                    raise RuntimeError(f"modified native dependency source: {name}/{relative}")
                if relative.endswith(".rs") or relative in ["Cargo.toml", "build.rs"]:
                    observed[relative] = actual
        vcs_path = directory / ".cargo_vcs_info.json"
        vcs = json.loads(vcs_path.read_text()) if vcs_path.exists() else None
        if name == "curve25519-dalek":
            assert vcs["git"]["sha1"] == DALEK_REVISION
        node = next(node for node in metadata["resolve"]["nodes"] if node["id"] == package["id"])
        result[name] = {"version": version, "registry_source": package["source"],
                        "package_checksum": locked["checksum"], "vcs": vcs,
                        "features": sorted(node["features"]), "sources": observed}
    (evidence / "native-sources.json").write_text(json.dumps(result, indent=2) + "\n")
    return result


def prepare_binding(metadata, lock_path, evidence):
    """Bind exact upstream modules safely inside a separate, authenticated test crate."""
    package = next(package for package in metadata["packages"] if package["name"] == "curve25519-dalek")
    source = Path(package["manifest_path"]).parent
    archive = source.parents[2] / "cache" / source.parent.name / "curve25519-dalek-4.1.3.crate"
    directory = evidence / "original-module-binding"
    directory.mkdir()
    originals = {}
    with tarfile.open(archive, "r:gz") as contents:
        for member in contents.getmembers():
            if not member.isfile():
                continue
            relative = Path(member.name.split("/", 1)[1])
            assert not relative.is_absolute() and ".." not in relative.parts
            destination = directory / relative
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes((source / relative).read_bytes())
            originals[str(relative)] = COMMON.digest(destination)
    (directory / "Cargo.toml").rename(directory / "upstream-Cargo.toml")
    originals["upstream-Cargo.toml"] = originals.pop("Cargo.toml")
    if "Cargo.lock" in originals:
        (directory / "Cargo.lock").rename(directory / "upstream-Cargo.lock")
        originals["upstream-Cargo.lock"] = originals.pop("Cargo.lock")
    lock = tomllib.loads(lock_path.read_text())
    versions = {package["name"]: package["version"] for package in lock["package"]}
    binding_manifest = f'''[package]
name = "solanalib-dalek-original-module-binding"
version = "0.1.0"
edition = "2021"
autolib = false
build = "build.rs"
publish = false

[workspace]

[[bin]]
name = "solanalib-dalek-original-module-binding"
path = "src/solanalib_binding_main.rs"

[features]
default = ["alloc"]
alloc = []

[dependencies]
cfg-if = "={versions['cfg-if']}"
subtle = {{ version = "=2.6.1", default-features = false }}
cpufeatures = "={versions['cpufeatures']}"

[build-dependencies]
rustc_version = "={versions['rustc_version']}"
'''
    (directory / "Cargo.toml").write_text(binding_manifest)
    (directory / "Cargo.lock").write_bytes(lock_path.read_bytes())
    driver = HERE / "rust-extended-points/src/main.rs"
    binding = HERE / "rust-extended-points/raw-binding.rs"
    for original, name in [(driver, "solanalib_point_driver.rs"), (binding, "solanalib_raw_binding.rs")]:
        shutil.copyfile(original, directory / "src" / name)
    suffix = b'''\n// Test-only crate-root suffix; the original lib.rs prefix above is byte-identical.
extern crate std;
extern crate self as curve25519_dalek;
#[path = "solanalib_raw_binding.rs"]
mod raw_binding;
#[path = "solanalib_point_driver.rs"]
mod point_driver;
fn main() { point_driver::main(); }
'''
    prefix = (source / "src/lib.rs").read_bytes()
    combined = prefix + suffix
    (directory / "src/solanalib_binding_main.rs").write_bytes(combined)
    assert combined[:len(prefix)] == prefix
    generated = {str(path.relative_to(directory)): COMMON.digest(path) for path in [
        directory / "Cargo.toml", directory / "src/solanalib_binding_main.rs",
        directory / "src/solanalib_point_driver.rs", directory / "src/solanalib_raw_binding.rs"]}
    for relative, checksum in originals.items():
        assert COMMON.digest(directory / relative) == checksum
    record = {"original_package": "curve25519-dalek 4.1.3", "original_revision": DALEK_REVISION,
        "original_files": originals, "generated_files": generated,
        "crate_root_prefix_bytes": len(prefix), "crate_root_prefix_sha256": hashlib.sha256(prefix).hexdigest(),
        "crate_root_suffix_sha256": hashlib.sha256(suffix).hexdigest(),
        "construction": "safe pub(crate) constructors, no unsafe casts, no changes to original module bodies",
        "raw_domain": "all limbs < 2^53, nonzero Z, curve and extended relations; Ristretto lift by recorded origin",
        "algorithm_boundary": "straus-* invokes original internal width-5 Straus at every length; vt-* uses public dispatch only below 190"}
    (evidence / "binding-sources.json").write_text(json.dumps(record, indent=2) + "\n")
    return directory, record, versions


def run_lean(executable, rows, evidence, jobs):
    """Run independent fixture shards using the same compiled functional implementation."""
    if jobs == 1:
        return COMMON.observations(COMMON.run([str(executable), str(evidence / "cases.tsv")],
                                             evidence / "lean-replay"))
    partitions = [rows[index::jobs] for index in range(jobs)]
    paths = []
    for index, partition in enumerate(partitions):
        path = evidence / f"lean-shard-{index}.tsv"
        path.write_text("".join("\t".join(row) + "\n" for row in partition))
        paths.append(path)
    def run_shard(item):
        index, path = item
        return COMMON.run([str(executable), str(path)], evidence / f"lean-shard-{index}")
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        output = "".join(pool.map(run_shard, enumerate(paths)))
    (evidence / "lean-replay.stdout").write_text(output)
    return COMMON.observations(output)


def group_observations(observations):
    """Independent mathematics predicts compressed/group outputs, not source limb choices."""
    return {label: "|".join(value.split("|")[:2]) for label, value in observations.items()}


def coordinate_observations(observations):
    """Literal source coordinates are a separate, stronger implementation comparison."""
    result = {}
    for label, value in observations.items():
        pieces = value.split("|")
        assert len(pieces) == 3, label
        limbs = pieces[2].split(".")
        assert len(limbs) == 20 and all(0 <= int(limb) < 2**64 for limb in limbs), label
        result[label] = pieces[2]
    return result


CORPUS_PARAMETERS = {
    "seeds": "seeds", "random_cases_per_seed": "random_cases",
    "raw_origins_per_seed": "raw_cases", "sequence_cases_per_seed": "sequence_cases",
    "sequence_length": "sequence_length", "max_explicit_length": "max_explicit_length",
}


def frozen_corpus(directory, args):
    """Replay authenticated, already generated inputs without choosing a new random corpus."""
    directory = directory.resolve()
    record_path = directory / "corpus-checkpoint.json"
    if not record_path.is_file():
        record_path = directory / "manifest.json"
    record = json.loads(record_path.read_text())
    artifacts = {}
    for name in ["cases.tsv", "raw-representations.json"]:
        artifacts[name] = COMMON.digest(directory / name)
        if artifacts[name] != record["artifacts"][name]:
            raise RuntimeError(f"saved corpus checksum mismatch: {name}")
    rows = [tuple(line.split("\t")) for line in (directory / "cases.tsv").read_text().splitlines()]
    assert all(len(row) == 5 for row in rows)
    assert len(rows) == record["cases"]
    assert len({row[0] for row in rows}) == len(rows)
    assert len({row[1:4] for row in rows}) == len(rows)
    raw_catalog = json.loads((directory / "raw-representations.json").read_text())
    for item in raw_catalog:
        assert item["recipe"].startswith("r/")
        assert raw_affine(item["recipe"][2:]) == recipe_point(item["origin"])
    for key, argument in CORPUS_PARAMETERS.items():
        setattr(args, argument, record[key])
    origin = {"directory": str(directory), "record": record_path.name,
              "record_sha256": COMMON.digest(record_path), "artifacts": artifacts,
              "reference_generation": "reused frozen expected values; raw validity independently rechecked"}
    return rows, raw_catalog, record.get("duplicate_input_cases_removed"), origin


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence-dir", type=Path, required=True)
    parser.add_argument("--reuse-corpus", type=Path,
                        help="reuse verified fixtures/catalog and inherit their generation parameters")
    parser.add_argument("--random-cases", type=int, default=128)
    parser.add_argument("--raw-cases", type=int, default=64)
    parser.add_argument("--sequence-cases", type=int, default=32)
    parser.add_argument("--sequence-length", type=int, default=128)
    parser.add_argument("--max-explicit-length", type=int, default=384)
    parser.add_argument("--seed", type=lambda value: int(value, 0), action="append", dest="seeds")
    parser.add_argument("--lean-jobs", type=int, default=4)
    args = parser.parse_args()
    if min(args.random_cases, args.raw_cases, args.sequence_cases, args.max_explicit_length) < 0:
        parser.error("case counts and maximum length must be nonnegative")
    if args.sequence_length < 1 or args.lean_jobs < 1:
        parser.error("sequence length and Lean jobs must be positive")
    if args.seeds is None:
        args.seeds = [0xDA1E2022AD]
    started = time.perf_counter()
    timings = {}
    evidence = args.evidence_dir.resolve()
    evidence.mkdir(parents=True, exist_ok=False)
    manifest = HERE / "rust-extended-points/Cargo.toml"
    paths = implementation_sources() + [Path(__file__), HERE / "run-points.py",
                                        HERE / "run-scalars.py", manifest,
                                        HERE / "rust-extended-points/src/main.rs",
                                        HERE / "rust-extended-points/raw-binding.rs",
                                        HERE / "rust-extended-points/README.md"]
    source_hashes = {str(path.relative_to(ROOT)): COMMON.digest(path) for path in sorted(paths)}
    if args.reuse_corpus is None:
        rows, raw_catalog, duplicates = fixtures(args)
        corpus_origin = None
    else:
        rows, raw_catalog, duplicates, corpus_origin = frozen_corpus(args.reuse_corpus, args)
    timings["fixtures_seconds"] = time.perf_counter() - started
    action = "Generated" if corpus_origin is None else "Reused"
    phase = "reference generation" if corpus_origin is None else "frozen corpus validation"
    print(f"{action} {len(rows)} distinct cases ({len(raw_catalog)} raw representatives); "
          f"{phase} {timings['fixtures_seconds']:.1f}s.", flush=True)
    fixture = "".join("\t".join(row) + "\n" for row in rows)
    fixture_path = evidence / "cases.tsv"
    fixture_path.write_text(fixture)
    expected = {row[0]: row[4] for row in rows}
    (evidence / "raw-representations.json").write_text(json.dumps(raw_catalog, indent=2) + "\n")
    corpus_record = {"schema_version": 1, "cases": len(rows),
        "duplicate_input_cases_removed": duplicates,
        **{key: getattr(args, argument) for key, argument in CORPUS_PARAMETERS.items()},
        "artifacts": {name: COMMON.digest(evidence / name)
                      for name in ["cases.tsv", "raw-representations.json"]},
        "corpus_origin": corpus_origin}
    if corpus_origin is not None:
        assert corpus_record["artifacts"] == corpus_origin["artifacts"]
    (evidence / "corpus-checkpoint.json").write_text(json.dumps(corpus_record, indent=2) + "\n")
    public_rows = [row for row in rows if not needs_binding(row)]
    public_fixture = "".join("\t".join(row) + "\n" for row in public_rows)
    (evidence / "public-cases.tsv").write_text(public_fixture)
    public_expected = {row[0]: row[4] for row in public_rows}
    env = dict(os.environ, RUSTFLAGS=COMMON.RUSTFLAGS,
               CARGO_TARGET_DIR=str(ROOT / ".lake/zk-extended-point-native"))
    cargo = ["rustup", "run", COMMON.TOOLCHAIN, "cargo"]
    metadata = json.loads(COMMON.run(cargo + ["metadata", "--locked", "--format-version", "1",
                                             "--manifest-path", str(manifest)],
                                     evidence / "native-metadata", env=env))
    dependencies = native_sources(metadata, manifest.parent / "Cargo.lock", evidence)
    COMMON.run(cargo + ["build", "--locked", "--release", "--manifest-path", str(manifest)],
               evidence / "native-build", env=env)
    binary = ROOT / ".lake/zk-extended-point-native/release/solanalib-zk-extended-point-reference"
    first = COMMON.run([str(binary)], evidence / "native-first", stdin=public_fixture)
    second = COMMON.run([str(binary)], evidence / "native-second", stdin=public_fixture)
    if first != second:
        raise RuntimeError("native runs disagree")
    native = COMMON.observations(first)
    COMMON.compare("registry Rust public API", native, public_expected)
    binding_dir, binding_sources, versions = prepare_binding(metadata, manifest.parent / "Cargo.lock", evidence)
    binding_flags = COMMON.RUSTFLAGS + " --cfg solanalib_raw_binding"
    binding_env = dict(os.environ, RUSTFLAGS=binding_flags,
                       CARGO_TARGET_DIR=str(ROOT / ".lake/zk-extended-point-binding-native"))
    binding_metadata = json.loads(COMMON.run(cargo + ["metadata", "--offline", "--format-version", "1",
        "--manifest-path", str(binding_dir / "Cargo.toml")], evidence / "binding-metadata", env=binding_env))
    for package in binding_metadata["packages"]:
        if package["source"] is not None:
            assert versions[package["name"]] == package["version"], package["name"]
    COMMON.run(cargo + ["build", "--offline", "--locked", "--release", "--manifest-path",
        str(binding_dir / "Cargo.toml")], evidence / "binding-build", env=binding_env)
    binding_binary = ROOT / ".lake/zk-extended-point-binding-native/release/solanalib-dalek-original-module-binding"
    binding_first = COMMON.run([str(binding_binary)], evidence / "binding-first", stdin=fixture)
    binding_second = COMMON.run([str(binding_binary)], evidence / "binding-second", stdin=fixture)
    if binding_first != binding_second:
        raise RuntimeError("original-module binding runs disagree")
    bound = COMMON.observations(binding_first)
    COMMON.compare("original-module Rust binding", group_observations(bound), expected)
    source_coordinates = coordinate_observations(bound)
    timings["native_seconds"] = time.perf_counter() - started - timings["fixtures_seconds"]
    print(f"Both original-module runs and both registry public-API runs agree; "
          f"{len(public_rows)} cases use the registry API. Building/replaying Lean.", flush=True)
    COMMON.run(["lake", "--wfail", "build", REPLAY_EXE], evidence / "lean-build")
    executable = ROOT / ".lake/build/bin" / REPLAY_EXE
    replay_command = [str(executable)]
    lean_start = time.perf_counter()
    lean = run_lean(executable, rows, evidence, args.lean_jobs)
    timings["lean_replay_seconds"] = time.perf_counter() - lean_start
    COMMON.compare("Lean", group_observations(lean), expected)
    COMMON.compare("literal output coordinate limbs", coordinate_observations(lean), source_coordinates)

    controls = []
    damaged = group_observations(lean)
    damaged[rows[0][0]] = "invalid"
    missing = group_observations(lean)
    missing.pop(rows[0][0])
    unexpected = dict(group_observations(lean), unexpected_fixture="invalid")
    for label, invalid in [("changed-value", damaged), ("missing-observation", missing),
                           ("unexpected-observation", unexpected)]:
        COMMON.reject_control(label, invalid, expected)
        controls.append({"name": label, "status": "rejected"})
    coordinate_damage = coordinate_observations(lean)
    coordinate_label = rows[0][0]
    damaged_limbs = coordinate_damage[coordinate_label].split(".")
    damaged_limbs[0] = str(int(damaged_limbs[0]) ^ 1)
    coordinate_damage[coordinate_label] = ".".join(damaged_limbs)
    COMMON.reject_control("changed-coordinate-only", coordinate_damage, source_coordinates)
    controls.append({"name": "changed-coordinate-only", "status": "rejected",
                     "compressed_and_identity_observations": "unchanged"})
    # The expected fixture column cannot be used to manufacture its observed result.
    representatives = {}
    for row in rows:
        representatives.setdefault((row[1], needs_binding(row)), row)
    poisoned = "".join("\t".join((*row[:4], "ignored-expected-column")) + "\n"
                       for row in representatives.values())
    poisoned_path = evidence / "poisoned-expected.tsv"
    poisoned_path.write_text(poisoned)
    selected_expected = {row[0]: row[4] for row in representatives.values()}
    native_poisoned = COMMON.observations(COMMON.run([str(binding_binary)],
                                          evidence / "native-poisoned", stdin=poisoned))
    lean_poisoned = COMMON.observations(COMMON.run(replay_command + [str(poisoned_path)],
                                                evidence / "lean-poisoned"))
    COMMON.compare("Rust with poisoned expected column", group_observations(native_poisoned), selected_expected)
    COMMON.compare("Lean with poisoned expected column", group_observations(lean_poisoned), selected_expected)
    COMMON.compare("poisoned column with literal coordinates", coordinate_observations(lean_poisoned),
                   coordinate_observations(native_poisoned))
    public_selected = [row for row in representatives.values() if not needs_binding(row)]
    public_poisoned = "".join("\t".join((*row[:4], "ignored-expected-column")) + "\n"
                              for row in public_selected)
    public_observed = COMMON.observations(COMMON.run([str(binary)], evidence / "public-poisoned",
                                                    stdin=public_poisoned))
    COMMON.compare("registry Rust with poisoned expected column", public_observed,
                   {row[0]: row[4] for row in public_selected})
    controls.append({"name": "expected-column-independence", "status": "passed",
                     "cases": len(selected_expected), "registry_cases": len(public_selected),
                     "implementations": ["original-module Rust", "registry Rust", "Lean"]})
    (evidence / "controls.json").write_text(json.dumps(controls, indent=2) + "\n")

    current = {str(path.relative_to(ROOT)): COMMON.digest(path) for path in sorted(paths)}
    if current != source_hashes:
        raise RuntimeError("a compared source file changed during replay; run again on stable sources")
    for group in ["original_files", "generated_files"]:
        for relative, checksum in binding_sources[group].items():
            assert COMMON.digest(binding_dir / relative) == checksum, relative
    (evidence / "Cargo.lock").write_bytes((manifest.parent / "Cargo.lock").read_bytes())
    compiler = COMMON.run(["rustup", "run", COMMON.TOOLCHAIN, "rustc", "-vV"],
                          evidence / "rustc-version")
    cfg = COMMON.run(["rustup", "run", COMMON.TOOLCHAIN, "rustc",
                      *COMMON.RUSTFLAGS.split(), "--print", "cfg"], evidence / "rustc-cfg")
    lean_version = COMMON.run(["lake", "env", "lean", "--version"], evidence / "lean-version")
    prefix = COMMON.run(["lake", "env", "lean", "--print-prefix"], evidence / "lean-prefix").strip()
    olean_root = ROOT / ".lake/build/lib/lean"
    compiled = {}
    for path in implementation_sources():
        module_path = COMMON.module_relative_path(path).with_suffix(".olean")
        artifact = olean_root / module_path
        compiled[str(module_path)] = COMMON.digest(artifact)
    coverage = Counter(row[1] for row in rows)
    lengths = Counter(f"{row[1]}:{0 if row[2] == '-' else len(row[2].split(','))}"
                      for row in rows if row[1].startswith(("vt-", "ct-", "straus-")))
    recipes = {recipe for row in rows for recipe in input_recipes(row)}
    raw_rows = [row for row in rows if any(recipe.startswith(("r/", "qr/")) for recipe in input_recipes(row))]
    raw_coverage = {
        "catalog_representatives": len(raw_catalog), "operations_with_raw_inputs": len(raw_rows),
        "operations": dict(sorted(Counter(row[1] for row in raw_rows).items())),
        "representatives_with_limb_at_least_2pow52": sum(item["limbs_at_least_2pow52"] > 0 for item in raw_catalog),
        "limbs_at_least_2pow52": sum(item["limbs_at_least_2pow52"] for item in raw_catalog),
        "coordinates_with_limb_at_least_2pow52": sum(item["coordinates_with_limb_at_least_2pow52"] for item in raw_catalog),
        "maximum_limb": max((item["maximum_limb"] for item in raw_catalog), default=0),
        "maximum_limb_bit_length": max((item["maximum_limb"].bit_length() for item in raw_catalog), default=0),
        "exclusive_bound": 2**53, "independent_extended_curve_nonzero_z_checks": "passed",
        "ristretto_lift": "each raw point is a nonzero projective scaling and equivalent-limb representation of its recorded source-constructible origin"}
    timings["total_seconds"] = time.perf_counter() - started
    result = {
        "status": "passed", "cases": len(rows), "registry_public_cases": len(public_rows),
        "native_runs": 2, "original_module_binding_runs": 2,
        "seeds": args.seeds, "random_cases_per_seed": args.random_cases,
        "corpus_origin": corpus_origin,
        "raw_origins_per_seed": args.raw_cases, "sequence_cases_per_seed": args.sequence_cases,
        "sequence_length": args.sequence_length, "max_explicit_length": args.max_explicit_length,
        "duplicate_input_cases_removed": duplicates, "distinct_point_recipes": len(recipes),
        "long_sequence_recipes": sum(recipe.startswith(("q/", "qr/")) for recipe in recipes),
        "raw_coverage": raw_coverage, "timings": timings, "lean_jobs": args.lean_jobs,
        "literal_output_coordinate_cases": len(source_coordinates),
        "negative_controls": 4, "expected_column_independence_cases": len(selected_expected),
        "operations": dict(sorted(coverage.items())), "msm_lengths": dict(sorted(lengths.items())),
        "curve25519_dalek": "4.1.3", "upstream_revision": DALEK_REVISION,
        "toolchain": COMMON.TOOLCHAIN, "rustflags": COMMON.RUSTFLAGS, "rustc_cfg": cfg.splitlines(),
        "rustc": compiler.strip(), "lean": lean_version.strip(),
        "binaries": {"native": COMMON.digest(binary), "original_module_binding": COMMON.digest(binding_binary),
                     "lean": COMMON.digest(executable),
                     "lean_runtime": COMMON.digest(Path(prefix) / "bin/lean")},
        "lean_execution": {"command": replay_command, "mode": "compiled executable",
                           "compiled_modules": compiled},
        "lean_toolchain_sha256": COMMON.digest(ROOT / "lean-toolchain"),
        "lake_manifest_sha256": COMMON.digest(ROOT / "lake-manifest.json"),
        "sources": source_hashes,
        "original_module_binding": binding_sources, "binding_rustflags": binding_flags,
        "native_source_checksums_verified": {name: len(data["sources"])
                                              for name, data in dependencies.items()},
        "artifacts": {path.name: COMMON.digest(path) for path in sorted(evidence.iterdir())
                      if path.is_file()},
        "boundary": "Finite returned-value comparison of source serial variable-time Straus, "
                    "constant-time Straus, variable-base multiplication, addition and subtraction. "
                    "Public source operations and independent valid raw representatives below 2^53 "
                    "are tested. Raw construction uses a separate safe binding with unchanged, "
                    "checksum-verified original modules. straus-* explicitly calls the internal "
                    "width-5 algorithm at arbitrary lengths; vt-* uses the public dispatcher only "
                    "below 190 terms. High-bit scalar bytes use public reduction. No timing claim, "
                    "authenticated source-call profile or general Rust equivalence proof."
    }
    (evidence / "manifest.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"Passed {len(rows)} distinct extended point cases against original-module Rust, Lean "
          f"and independent arithmetic; {len(public_rows)} also match the registry API. "
          "Two runs of each native reference, four rejected controls, and expected-column independence.")
    print(evidence)


if __name__ == "__main__":
    main()
