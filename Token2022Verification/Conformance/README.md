# Dalek and sigma verifier development comparisons

These runners compare the direct Lean implementations with authenticated
curve25519-dalek 4.1.3 and the nine SDK 8.0.1 verifier bodies selected by Agave
4.4.2. Dalek operations also have independent arithmetic comparisons. The native
compiler is Rust `1.98.1`, matching the [Agave 4.4.2 toolchain pin](https://github.com/anza-xyz/agave/blob/1def29ed73e3b6ab84dae0a0df02658b412ae67a/rust-toolchain.toml#L2);
the proved operation profile is serial u64.
The verifier runner can additionally replay the same inputs with ordinary host
Dalek dispatch. The [deployment review](../Evidence/zk-verifier-deployment-review.md)
records how this source target relates to current mainnet Token-2022 11.1.0.

The complete corpus passed **197,131 case observations** with Rust 1.98.1 on
2 December 2026:

| Suite | Cases |
| --- | ---: |
| Scalar operations, two seeds | 127,486 |
| Basic point operations, two seeds | 22,396 |
| Extended point operations and raw coordinates | 17,111 |
| Nine SDK 8.0.1 verifiers | 24,138 |
| SDK proof parsers | 6,000 |

This total counts each fixture once per campaign, including repeated scalar and
basic-point baseline/boundary inputs across seeds. Repeated native executions and
ordinary host replay supply further agreement evidence within these counts.
The [validation receipt](../Evidence/zk-verifier-validation.json) records the
compiler identity, reproduction commands, input and observation hashes, and
formal audits. Raw run artifacts remain in local, ignored
evidence directories; the commands below create fresh evidence.

Run from the repository root with fresh evidence directories:

```sh
python3.12 Math/Conformance/run-scalars.py --evidence-dir .lake/zk-scalar-evidence
python3.12 Math/Conformance/run-points.py --evidence-dir .lake/zk-point-evidence
python3.12 Math/Conformance/run-extended-points.py --evidence-dir .lake/zk-extended-point-evidence
python3.12 Token2022Verification/Conformance/run-verifiers.py --evidence-dir .lake/zk-verifier-evidence --host-replay
```

## Scalar and compressed-point campaigns

The scalar and basic-point runners include 561-case and 289-case baseline
corpora. `--campaign-cases` adds seeded inputs and explicit boundary
cases; `--seed` records the selected seed. The expanded scalar runner covers
12 operations, including the actual `From<u64>` implementation, arbitrary
64-byte reduction, canonical parsing and arithmetic after successful parsing.
Ordinary reducing constructors and canonical parsing remain separate entry paths.
It covers order, byte, limb, carry and signed-digit boundaries, sparse/dense
values and rejected canonical encodings.

The point runner covers independently constructed affine points, arbitrary
compressed encodings, both decompression rejection stages, roundtrips, identity
and cancellation, and three-term MSM. Invalid point inputs with zero scalar
weight still exercise the source decoding behavior. Its oracle uses prime-field
inversion and square roots, affine Edwards addition and binary multiplication,
independent of the source carries, addition chains and Straus loop.

Two complete scalar campaigns passed **127,486 cases** (113,204 distinct
operation/input combinations), including **11,116 wide reductions** and
**10,134 actual u64 constructors**. Two basic-point campaigns passed **22,396
cases** (20,723 distinct combinations): 14,004 decoding and 8,392 MSM cases.
Each campaign has two matching native executions and seven rejection controls.
Poisoned expected columns check that the Lean and Rust drivers compute their own
observations. These counts include repeated baseline and boundary cases across
seeds; the distinct counts remove those repetitions and unused unary operands.

The Rust 1.98.1 manifests, frozen fixtures and source inventories are under
`.lake/token2022-rust-1.98.1/`, in the directories `scalars-1/`, `scalars-2/`,
`basic_points-1/` and `basic_points-2/`.

## Extended point and raw representation campaigns

The [extended runner](../../Math/Conformance/rust-extended-points/README.md) compares all eleven operation
kinds: addition, subtraction, representation observations, variable-base
multiplication, constant-time MSM, and variable-time MSM with canonical or
reducing scalars. It tests the actual verifier lengths, empty/singleton cases,
long sequences retaining intermediate coordinates, cancellation, repeated points,
identity/torsion representatives and raw coordinates below `2^53`.

The final campaign passed **17,111 distinct cases**. It includes **994** distinct
valid raw representatives, **748** containing a limb at least `2^52`; the largest
limb is `2^53 - 1`. Every result agrees with independent group arithmetic and the
original Dalek module binding, and every one of the twenty literal output limbs
agrees between Lean and Rust. **9,096** cases also agree with the unchanged
registry public API. Four controls reject altered/missing/extra results and a
changed coordinate limb even when the compressed result is unchanged.

The test binding appends access helpers to the original Dalek crate root and
preserves the original module bytes. Raw constructors use existing crate-visible
fields, with no unsafe casts. Each raw input is checked against the coordinate
bound, nonzero Z, curve and extended-coordinate equations, and its recorded valid
origin. Explicit width-five Straus tests reach 384 terms, including 50 cases at
or above 190; these call that internal algorithm directly. They do not assert
that the public dispatcher selects Straus at those lengths.

The Rust 1.98.1 record is `.lake/token2022-rust-1.98.1/extended-points/manifest.json`.
`--reuse-corpus <saved-evidence-directory>` authenticates and replays exactly the
saved corpus and raw catalog after a source change. See the README of the runner for
all generation parameters and representation recipes.

## SDK 8.0.1 verifier and parser campaigns

The [verifier runner](run-verifiers.py) targets revision
`509d67bb656a61f1be121a66afebb4338401ffb0`, authenticated through the published
SDK 8.0.1 archive. Its [test entry binding](rust-verifiers/build.rs) compiles the
original SDK sigma module files byte for byte with `#[path]`, using the
original SDK encryption, error and transcript dependencies. The fixture/oracle
crate does not reimplement the verifier bodies.

All 104 resolved SDK dependency packages match versions and archive checksums
from the Agave 4.4.2 lock. The only additional registry package is `hex`, used by
the harness. Unpacked registry files are checked against their archive contents
before and after each run. Dalek stays **4.1.3** and Merlin **3.0.0**; the separate
SDK repository lock selects Dalek 4.2.0. The comparison uses the Agave package
versions and compiler pin with the feature configuration of the harness.
Correspondence with the complete validator feature configuration and a deployed
validator binary remains an additional obligation.

The unchanged `.verify` methods compute native results and final transcript
probes. A separate prefix recorder supplies only the 64-byte challenge tape.
Lean receives no expected result and records its actual append/challenge events.
A native replayer sends those events through real Merlin, checking every squeezed
byte and a final 32-byte probe against the transcript returned by the source verifier.
These finite observations are separate from a theorem about Merlin state equality.

The SDK 8.0.1 campaign includes the following **138 regression cases**:

| Family | Cases | Accept | Public identity | Announcement validation | Deserialization | Algebraic failure |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Public key | 6 | 1 | 1 | 2 | 1 | 1 |
| Zero ciphertext | 11 | 1 | 4 | 2 | 2 | 2 |
| Ciphertext–commitment | 17 | 2 | 4 | 5 | 3 | 3 |
| Ciphertext–ciphertext | 20 | 2 | 4 | 7 | 4 | 3 |
| Grouped two | 14 | 3 | 2 | 3 | 3 | 3 |
| Grouped three | 17 | 3 | 3 | 4 | 4 | 3 |
| Batched two | 15 | 3 | 3 | 3 | 3 | 3 |
| Batched three | 18 | 3 | 4 | 4 | 4 | 3 |
| Percentage | 20 | 2 | 3 | 7 | 3 | 5 |
| Total | 138 | 20 | 28 | 37 | 27 | 26 |


The regressions cover every public guard, guarded and unguarded announcement
identity slot, announcement-decode position and serialized scalar field. They
include both percentage branches, honest zero-nonce cases, nonzero cancellation,
permitted zero auditors/handles, zero combined handles, an entirely zero second
ciphertext, and permitted zero commitment openings/masking nonces. Coverage is
checked against native outcomes. Zero ciphertext with `Y_D = 0` reaches the
algebraic check; no transcript guard is added.

The broader campaign adds fresh SDK constructor proofs for all nine families,
varied keys/witnesses/public data, transcript contexts and single/multiple-field
mutations. Wrong proof lengths and noncanonical scalar bytes exercise actual SDK
`from_bytes` and the Lean test parser adapter. They are counted as **parser**
cases separately from cases reaching `.verify`; unsupported stored Scalars are
never fabricated. The adapter adds no formal SDK proof-parser theorem.

The final campaign passed **24,138 verifier cases** (138 frozen regressions plus
24,000 new cases) and **6,000 parser cases**. The serial and ordinary-host native
builds each replayed the complete corpus twice. Real Merlin replay agreed on
218,898 append events, 41,729 challenge events (2,670,656 challenge bytes), and
30,138 final probes. All five negative controls rejected the injected errors.
The Rust 1.98.1 record is `.lake/token2022-rust-1.98.1/sdk-verifiers/manifest.json`.

The fixture-design seed controls keys, witnesses, contexts and mutation recipes.
The unchanged SDK constructors still use `OsRng` for proof randomness, so the seed
alone does not reproduce proof bytes. `--check-seed` verifies the repeatable design
with fresh constructor randomness. Freeze `cases.jsonl` for exact replay.

A large run uses:

```sh
python3.12 Token2022Verification/Conformance/run-verifiers.py \
  --evidence-dir .lake/zk-verifier-sdk8-new \
  --campaign-cases 24000 --parser-cases 6000 --seed 0x20261202 \
  --workers 8 --host-replay --check-seed
```

To replay the exact saved proof bytes, supply `--fixtures <saved-cases.jsonl>` to
a fresh evidence directory. Five controls reject a changed result, a changed
parser/verifier stage, missing observations, a changed challenge byte and a
changed final transcript probe. The last control appends data after all challenges,
so earlier challenge agreement cannot conceal the error.

`--host-replay` builds the same source/dependency profile with ordinary host Dalek
selection instead of the forced serial flags. It repeats every frozen input twice
and replays the Lean events through Merlin. This compares outputs and transcript
observations; it supplies no formal correctness proof for SIMD or runtime dispatch.

Actual Merlin challenges are never overridden. Conditional formal acceptance
results for an identity combined commitment assume the represented inputs,
honest formulas, generator conditions and observed `t = -1`; they do not construct
a native proof or provider with that challenge. The native batch regressions
cover zero combined handles, not that different fixed-point construction.

## Evidence and limits

Evidence directories retain fixtures, native and Lean observations, build logs,
compiler/binary/compiled-module identities, Cargo locks and hashes of the actual
transitive implementation and driver sources. Source and compiled hashes must
remain unchanged through a run. A changed file needs fresh evidence before those
bytes are reported as tested. The extended and verifier runs check the original
native dependency archives and their local files as well.

These tools are separate from the authenticated shared library-conformance
catalog; omitted catalog entries remain in
[not-tested.toml](../../tools/library-conformance/not-tested.toml). The private sigma test
binding is not a public SDK source-call profile. Timing, physical memory erasure,
allocation failures, complete prover/RNG behavior and general Rust equivalence
remain outside these finite comparisons. The separate
[mathematical layer](../DEVELOPMENT.md) proves the direct
Dalek laws and A–D. Its [catalog](../VERIFIERS.md) records
the transcript, generator, representation and source-correspondence boundaries.
