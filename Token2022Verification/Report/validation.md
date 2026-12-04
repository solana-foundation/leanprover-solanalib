# Validation and source record

Validation combines formal checking of the Lean development with direct comparisons against the assessed Rust source.
The Lean checks establish the stated properties of the direct definitions under their representation and interface premises.
The comparison campaigns exercise the connection to Rust by running both implementations on the same inputs and examining their results, including failures and transcript effects.
The [validation receipt](../Evidence/zk-verifier-validation.json), completed on 2 December 2026, identifies the proof audits and comparison manifests by SHA-256.
It records the complete comparison corpus passing with the compiler pinned by the assessed Agave release.

## Assessed source

The development uses the following versions and source revisions:

| Component | Version and revision |
| --- | --- |
| Sigma verifier SDK | `solana-zk-sdk` **8.0.1**, [`509d67bb656a61f1be121a66afebb4338401ffb0`](https://github.com/solana-program/zk-elgamal-proof/tree/509d67bb656a61f1be121a66afebb4338401ffb0/zk-sdk). |
| Dalek operations | `curve25519-dalek` **4.1.3**, [`5312a0311ec40df95be953eacfa8a11b9a34bc54`](https://github.com/dalek-cryptography/curve25519-dalek/tree/5312a0311ec40df95be953eacfa8a11b9a34bc54/curve25519-dalek), serial/u64. |
| Runtime dependency reference | Agave **4.4.2**, [`1def29ed73e3b6ab84dae0a0df02658b412ae67a`](https://github.com/anza-xyz/agave/tree/1def29ed73e3b6ab84dae0a0df02658b412ae67a). |
| Token-2022 deployment attribution | **11.1.0**, [`8867f751c0f69367ba03af4f85510b5611989491`](https://github.com/solana-program/token-2022/tree/8867f751c0f69367ba03af4f85510b5611989491). |
| Transcript implementation used in comparisons | Merlin **3.0.0**. |
| Lean toolchain | Lean **4.34.0**, with the existing repository dependency pins. |
| Native comparison compiler | Rust **1.98.1**, matching the [Agave toolchain pin](https://github.com/anza-xyz/agave/blob/1def29ed73e3b6ab84dae0a0df02658b412ae67a/rust-toolchain.toml#L2). |

The sigma verifiers execute in the native proof builtin supplied by the validator runtime, so the Agave release determines the runtime dependency reference for this assessment.
The Token-2022 program is deployed as an SBF artifact.
The [deployment review](../Evidence/zk-verifier-deployment-review.md) records the observed mainnet bytes and matching third-party source attribution for that artifact.
Relating the assessed source to deployed execution requires the source-to-binary correspondence described in that review, together with the relevant compiler and feature configuration.

The [SDK source registry](../../packages/solanalib-specs/source-map/solana-zk-sdk.json) and [Dalek source registry](../../packages/solanalib-specs/source-map/curve25519-dalek.json) record the source files and the direct Lean implementations.

## Compiler selection

The relevant compiler for comparing these nine native verifiers is the compiler selected by the assessed Agave release.
Agave 4.4.2 pins stable Rust **1.98.1**, and its [CI version-selection script](https://github.com/anza-xyz/agave/blob/1def29ed73e3b6ab84dae0a0df02658b412ae67a/ci/rust-version.sh#L23) reads that pin as the default stable compiler.
The [Cargo wrapper](https://github.com/anza-xyz/agave/blob/1def29ed73e3b6ab84dae0a0df02658b412ae67a/cargo#L24) selects this stable version for the default build path, and [release packaging](https://github.com/anza-xyz/agave/blob/1def29ed73e3b6ab84dae0a0df02658b412ae67a/scripts/create-release-tarball.sh#L106) prepares the stable toolchain before invoking the build.
The shared comparison runners select that exact version.

All **197,131 case observations** passed with Rust 1.98.1.
The campaigns authenticate their input files and record the observations produced by Rust and Lean.
The SDK campaign included the serial and ordinary host builds and the Merlin transcript replay.
Each campaign passed its negative controls.
The [validation receipt](../Evidence/zk-verifier-validation.json) records the exact compiler identity, reproduction commands, input hashes and comparison outcomes for all six campaigns.

The other source repositories specify compilers for their own build and test workflows.
At the assessed Token-2022 revision, the [host toolchain file](https://github.com/solana-program/token-2022/blob/8867f751c0f69367ba03af4f85510b5611989491/rust-toolchain.toml#L2) pins Rust **1.93.0**.
The [Makefile](https://github.com/solana-program/token-2022/blob/8867f751c0f69367ba03af4f85510b5611989491/Makefile#L1) selects `nightly-2026-01-22` for its lint and host-test targets, and delegates SBF compilation to `cargo build-sbf`, with Solana CLI **4.0.1** recorded in the [workspace metadata](https://github.com/solana-program/token-2022/blob/8867f751c0f69367ba03af4f85510b5611989491/Cargo.toml#L53).
The standalone SDK source pins Rust **1.93.1** in its [toolchain file](https://github.com/solana-program/zk-elgamal-proof/blob/509d67bb656a61f1be121a66afebb4338401ffb0/rust-toolchain.toml#L2).
The native comparison uses the Agave pin because the runtime supplies the assessed verifier execution.

## Formal checks

The mathematical build and declaration audit passed for 91 modules, covering 2,596 declarations and 2,062 theorems.
The audit checks the dependencies of the proved declarations and permits the standard logical axioms `propext`, `Classical.choice` and `Quot.sound`.
Its scope includes the adopted field and group mathematics and the certificate support used by the verifier development.
The accompanying source-adoption checks cover 85 records across 59 destination files, identifying the mathematical material incorporated into the public proofs.

The source-registry audit connects the implementation files to the assessed Rust sources.
It checked the 35 added production modules, 16 registered models, 27 immutable Rust source files and 16 API anchors, and the focused implementation and specification builds passed.
The [validation receipt](../Evidence/zk-verifier-validation.json) records the scope of each check so that these totals can be traced to the completed audits.

The following commands check the mathematical layer and the report from the repository root:

```sh
just test-math
python3.12 Token2022Verification/Report/check.py
```

The report check validates the source hashes, literal theorem quotations, specification hashes and local links.
The theorem links resolve to the proved declarations in the repository.

## Rust and Lean comparisons

The campaigns cover scalar and point operations as well as the complete verifier calls reached through the SDK test binding.
They include ordinary inputs, arithmetic boundaries, identity points, malformed encodings and proof mutations, with the following completed case counts:

| Campaign | Passed case observations | Coverage |
| --- | ---: | --- |
| Scalar operations | 127,486 | Twelve operations, canonical parsing, arithmetic, wide reduction and the source `u64` constructor, across two seeds. |
| Basic point operations | 22,396 | Decoding and three-term multiscalar multiplication, across two seeds. |
| Extended point operations | 17,111 | Eleven operation kinds, raw coordinates, long sequences, variable-base multiplication and both multiscalar algorithms. |
| Sigma verifiers | 24,138 | All nine families, including 138 preserved regression cases and 24,000 further cases. |
| Proof parsers | 6,000 | Noncanonical scalar bytes, incorrect proof lengths and their error results. |
| **Total** | **197,131** | The total counts each input once per campaign. |

The counting unit is one input within a campaign.
The scalar and basic-point totals include baseline and boundary inputs repeated across seeds, giving distinct operation/input counts of 113,204 and 20,723 respectively.
Repeated native executions and ordinary host replay exercise the same frozen inputs; their contribution is additional agreement evidence within the case counts shown above.

The extended-point campaign exercises the concrete coordinate domain used by the operation proofs.
It contains 994 raw representatives, including 748 with a limb at least `2^52`, and reaches the maximum admitted limb value `2^53 - 1`.
Lean and the binding to the original Dalek modules agree on all twenty literal output limbs for every case, and independent group arithmetic agrees with the represented results.
Of these cases, 9,096 additionally agree with the registry public API.
The explicit internal width-five Straus tests reach 384 terms; the connection to public dispatch uses the source threshold and the call sizes reached by the verifiers.

The SDK comparison obtains its reference results by compiling the original verifier module files through a test entry binding, preserving the original bytes of the verifier bodies.
All 104 resolved SDK dependency packages match the versions and archive checksums selected by the Agave reference lockfile, and the harness checks the unpacked registry files against their authenticated archives.
These checks identify the source and dependency versions that actually supply the comparison results.

The serial and ordinary host builds each replayed the complete SDK corpus twice.
The transcript comparison checks the intermediate observations by sending the events recorded by Lean through Merlin and comparing the produced challenge bytes and final probes with native execution.
It agreed across 218,898 append events, 41,729 challenge events carrying 2,670,656 bytes, and 30,138 final probes.
Five negative controls confirmed that the comparison rejects changes to a result, an entry stage, the observation set, a challenge byte and a final transcript probe.
The parser cases compare the Lean adapter with the SDK `from_bytes` methods, providing finite evidence for malformed lengths and scalar encodings.
Formal verification of the complete SDK parser remains an additional obligation.

The following command reproduces the size and design of the SDK campaign in a fresh evidence directory:

```sh
python3.12 Token2022Verification/Conformance/run-verifiers.py \
  --evidence-dir .lake/report-sdk-verifier-comparison \
  --campaign-cases 24000 --parser-cases 6000 --seed 0x20261202 \
  --workers 8 --host-replay --check-seed
```

The seed determines the fixture design, including witnesses, public inputs, contexts and mutation recipes.
The SDK constructors obtain proof randomness from `OsRng`, so reproducing the exact proof bytes requires the saved `cases.jsonl` file through the `--fixtures` option.
The recorded SDK inputs can be replayed into a fresh evidence directory:

```sh
python3.12 Token2022Verification/Conformance/run-verifiers.py \
  --fixtures .lake/token2022-rust-1.98.1/sdk-verifiers/cases.jsonl \
  --evidence-dir .lake/report-sdk-verifier-replay \
  --workers 16 --host-replay
```

The [comparison documentation](../Conformance/README.md) gives the commands for the Dalek campaigns and the evidence requirements.

## Retained evidence and execution scope

The [validation receipt](../Evidence/zk-verifier-validation.json) records hashes of the proof-audit records, comparison manifests and frozen inputs, together with the compiler pins and reproduction commands.
Raw fixtures, observations and build logs are retained in the local evidence directories identified by the receipt.
The [report provenance](provenance.json) connects the report to its source files and exact statement quotations.
Together, these records let a reader identify the checked development, the claims quoted from it and the campaigns used to compare its execution with Rust.

The [source inventory](../Evidence/source-inventory.json) identifies the 134 Lean modules and eleven Rust harness source files under `Token2022Verification/` and `Math/`.
The report checker verifies the complete inventory and its file hashes, together with the source identities of the comparison runners.

The formal Dalek results cover the serial/u64 algorithms and their returned values.
The ordinary host build enables the available Dalek dispatch and supplies finite agreement results.
Formal SIMD verification, runtime-dispatch correctness and timing security remain additional obligations.
The transcript probes supply finite observations of Merlin behavior.
A general theorem relating the complete Merlin states remains an additional obligation.
