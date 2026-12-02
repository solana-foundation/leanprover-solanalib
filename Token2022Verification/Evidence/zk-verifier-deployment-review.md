# ZK verifier deployment record

The assessed sources are the nine direct sigma verifiers in SDK 8.0.1 and the selected Dalek 4.1.3 serial/u64 operations.
Agave 4.4.2 supplies the runtime dependency reference for this assessment.
The [evidence record](zk-verifier-deployment-evidence.json) identifies the source revisions, authenticated archives and mainnet observations supporting that selection.

The Token-2022 program, native proof builtin and off-chain clients are separate components.
The scope of this development is the [nine sigma verifiers](../VERIFIERS.md) and their selected curve operations.
Connecting these results to deployed execution requires the source and binary correspondence described below.

| Component | Assessed source |
| --- | --- |
| Token-2022 program | [11.1.0, `8867f751c0f69367ba03af4f85510b5611989491`][token], attributed to the observed artifact below. |
| Sigma verifier SDK | [8.0.1, `509d67bb656a61f1be121a66afebb4338401ffb0`][sdk]. |
| Runtime dependency reference | [Agave 4.4.2, `1def29ed73e3b6ab84dae0a0df02658b412ae67a`][agave]. |
| Selected Dalek implementation | 4.1.3, serial/u64, at `5312a0311ec40df95be953eacfa8a11b9a34bc54`. |

## Observed mainnet deployment

Read-only RPC observations at **03:55:40–03:55:43 Pacific (PST), 2 December 2026** used `getGenesisHash`, `getVersion`, finalized `getMultipleAccounts` and `getBlockTime`.
Both `https://api.mainnet-beta.solana.com` and `https://solana-rpc.publicnode.com` returned mainnet genesis `5eykt4UsFv8P8NJdTREpY1vzqKqZKvdpKuc147dw2N9d`.
Their finalized account contexts were **476559387** and **476559394**.
These observations describe the recorded capture.

- Token program: `TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb`.
- ProgramData: `DoU57AYuPFu2QU514RktNPG22QhApEjnKxnBcu4BHDTY`, owned by `BPFLoaderUpgradeab1e11111111111111111111111`.
- Last upgrade: **slot 460497271**, **23 October 2026, 08:39:54 Pacific (PDT)**, equivalent to `2026-10-23T15:39:54Z`.
- Upgrade authority: `AeLmXCbPaQHGWRLr2saFsEVfmMNuKnxRAbWCT9P5twgz`.
- Artifact SHA-256, after removing the 45-byte loader metadata and trailing zero bytes: **`5e888b294bd1941bfc47107a73d5e40bb24fde0d639f69099e7920ad8b6413d9`**, 611,041 bytes.

The primary RPC supplied complete account bytes.
The second independently confirmed the loader header, upgrade slot and authority.
At the recorded observation time, [Osec status][osec-status] and [status-all][osec-all] reported a verified build for `8867f751…` whose executable and on-chain hashes both matched the fetched artifact.
The matching status-all record listed the same signer as the observed upgrade authority.
The immutable [program manifest][token] identifies version 11.1.0.

The source attribution rests on that matching third-party build record.
Independent reproduction of the 11.1.0 build and independent validation of the attestation signature remain additional obligations.
The literal verification-time field from the service was `2026-10-23T15:43:22.904525`.

## SDK 8.0.1 and the native builtin

Both queried RPC nodes reported **4.4.2**.
The standard [Agave 4.4.2 lockfile][agave-lock] selects **SDK 8.0.1**, **Dalek 4.1.3** and **Merlin 3.0.0**.
The [SDK archive][sdk-archive] matches its lockfile checksum, and its VCS metadata identifies `509d67bb…`.
The standalone SDK repository lock selects Dalek 4.2.0; the assessed native dependency profile uses the Agave release lock.
The [source registry](../../packages/solanalib-specs/source-map/solana-zk-sdk.json) records the immutable SDK files used by the hand port.

The executable proof account `ZkE1Gama1Proof11111111111111111111111111111` is owned by `NativeLoader1111111111111111111111111111111`.
Its data contains the marker `zk_elgamal_proof_program`.
The [Agave wrapper][builtin] calls SDK verification.
Its disable feature is active at slot **347760000**, and its re-enable feature is active at **424224000**, as confirmed by both RPCs.
The wrapper rejects when the disable feature is active and the re-enable feature is inactive, so these observed features permit verification in that source.

RPC version strings identify the reported software version at each queried node.
Correspondence with every validator binary, build configuration and CPU-selected backend remains an additional obligation.
The formal Dalek results cover the serial/u64 implementation.
The native comparisons use Rust **1.98.1**, the compiler pinned by the assessed Agave release; the [validation report](../Report/validation.md#compiler-selection) explains that selection.

## Evidence and verification scope

These SHA-256 values identify the assessed inputs and observations:

| Evidence | SHA-256 |
| --- | --- |
| Complete observed ProgramData bytes | `babc437405bea7f9d4083097a7266db84de58330bdc41c2b54f1f4e4c66aaa94` |
| ProgramData 45-byte header | `44e7ffbcb92a5c82a85a0d77699294d89c57daea032fae4491c8522a092a52c0` |
| Matching Osec status-all response | `a0c57d7f9ca021ecd5d7b2617c6aaf6e5eeffb2815d545f6502916701e5664fc` |
| SDK 8.0.1 registry archive | `a18fd5e2a38748586f3e91010ab21acc3d3c10e1f64848b5d1e8943ac3f2ca70` |
| Agave 4.4.2 lockfile | `b1a9d09e8c34be62f0ed88b6b54872138bdcbb2b3820d5100198caf0f0822951` |

The [validation receipt](zk-verifier-validation.json) records the checks covering 2,062 mathematical theorems across 91 modules, 16 source-registry models with 27 immutable source files, and 197,131 finite comparison cases.
The SDK campaign includes 24,138 verifier cases and 6,000 parser cases, with matching serial and ordinary-host native executions and real Merlin replay.
The Dalek campaigns include literal coordinate comparisons across the stated 53-bit input domain.
Exact manifest hashes identify the local evidence; the [comparison documentation](../Conformance/README.md) provides reproduction commands and counting rules.

The [source boundary](../../packages/solanalib-specs/source-notes/functional-zk-verifiers.md) states the representation, parser, transcript and generator obligations.
Formal verification of Token-2022 handlers, builtin account and instruction processing, complete prover execution, compiler correctness and deployed execution requires additional work beyond the nine verifier results.
CPI is described through its invocation contract.

[token]: https://github.com/solana-program/token-2022/blob/8867f751c0f69367ba03af4f85510b5611989491/program/Cargo.toml#L3
[sdk]: https://github.com/solana-program/zk-elgamal-proof/tree/509d67bb656a61f1be121a66afebb4338401ffb0/zk-sdk/src/sigma_proofs
[agave]: https://github.com/anza-xyz/agave/tree/1def29ed73e3b6ab84dae0a0df02658b412ae67a
[agave-lock]: https://github.com/anza-xyz/agave/blob/1def29ed73e3b6ab84dae0a0df02658b412ae67a/Cargo.lock#L11805
[builtin]: https://github.com/anza-xyz/agave/blob/1def29ed73e3b6ab84dae0a0df02658b412ae67a/programs/zk-elgamal-proof/src/lib.rs#L175
[sdk-archive]: https://static.crates.io/crates/solana-zk-sdk/solana-zk-sdk-8.0.1.crate
[osec-status]: https://verify.osec.io/status/TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb
[osec-all]: https://verify.osec.io/status-all/TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb
