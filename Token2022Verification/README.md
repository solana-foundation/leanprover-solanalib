# Token2022 verification

This development contains direct Lean implementations of nine Token2022 sigma verifiers, the associated A–D proofs and Rust comparison tools.
The [verification report](Report/README.md) presents the scope, theorems, findings and validation evidence.

The source target is `solana-zk-sdk` 8.0.1 as selected by Agave 4.4.2, with `curve25519-dalek` 4.1.3.
The [deployment review](Evidence/zk-verifier-deployment-review.md) records the connection to mainnet Token2022 11.1.0 and the assumptions concerning deployed execution.

The development is arranged as follows:

| Material | Location |
| --- | --- |
| Report and literal theorem statements | [Report](Report/README.md) |
| Direct Lean verifier implementations | [Solanalib/Specs/SolanaZkSdk](Solanalib/Specs/SolanaZkSdk.lean) |
| A–D proofs and protocol mathematics | [Solanalib/Math/SolanaZkSdk](Solanalib/Math/SolanaZkSdk.lean) |
| Verifier scenarios | [SolanalibTest/Specs/SolanaZkSdk](SolanalibTest/Specs/SolanaZkSdk.lean) |
| Rust–Lean verifier comparisons | [Conformance](Conformance/README.md) |
| Deployment and validation records | [Evidence](Evidence/zk-verifier-validation.json) |
| Detailed proof guide and theorem catalog | [DEVELOPMENT.md](DEVELOPMENT.md) and [VERIFIERS.md](VERIFIERS.md) |
| Adopted mathematics and source records | [CONTRIBUTIONS.md](CONTRIBUTIONS.md) and [provenance.json](provenance.json) |
| Shared Dalek implementations and mathematics | [../Math](../Math/README.md) |

The nine families are public-key validity, zero ciphertext, ciphertext–commitment equality, ciphertext–ciphertext equality, grouped validity with two and three handles, batched grouped validity with two and three handles, and percentage with cap.
A connects acceptance to the documented equations, with distinct folding weights where required.
B proves acceptance from those equations and the implemented guards.
C proves rejection of the guarded identities.
D characterizes acceptance of honest proof data, including the zero-nonce and cancellation cases.
The report gives the exact premises and conclusions.

All libraries belong to the root SolanaLib Lake package.
The public namespaces are `Solanalib.Specs.SolanaZkSdk` and `Solanalib.Math.SolanaZkSdk`.
Run the following commands from the repository root:

```sh
lake build Solanalib.Specs.SolanaZkSdk SolanalibTest.Specs.SolanaZkSdk
just test-math
python3.12 Token2022Verification/Report/check.py
```

Copyright (c) 2026 Harmonic.
The [central notice](NOTICE.md) records the attribution for adopted mathematics, and the [repository notice](../NOTICE.md) covers the direct implementations and supporting tools.
