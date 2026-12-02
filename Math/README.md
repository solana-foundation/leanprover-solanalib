# Dalek implementations and mathematics

This directory contains the shared direct Lean implementation of selected `curve25519-dalek` 4.1.3 serial/u64 operations and the mathematical proofs of those operations.
The [Token2022 verification](../Token2022Verification/README.md) uses this development for its nine sigma verifiers.

The source layout separates executable definitions from mathematical proofs:

| Material | Location |
| --- | --- |
| Scalar, field, coordinate and Ristretto implementations | [Solanalib/Specs/Curve25519Dalek](Solanalib/Specs/Curve25519Dalek.lean) |
| Field, Edwards and Ristretto mathematics; concrete operation proofs | [Solanalib/Math/Curve25519Dalek](Solanalib/Math/Curve25519Dalek.lean) |
| Implementation scenarios | [SolanalibTest/Specs/Curve25519Dalek](SolanalibTest/Specs/Curve25519Dalek.lean) |
| Rust–Lean operation comparisons | [Conformance](Conformance/README.md) |
| Mathematical adoption records and reviewed file hashes | [provenance.json](provenance.json) |
| Copyright and named authors of adopted mathematics | [NOTICE.md](NOTICE.md) |
| Licence and notices for the source Dalek implementation | [curve25519-dalek.txt](licenses/curve25519-dalek.txt) |

The operation proofs cover scalar arithmetic and encoding, field arithmetic and square roots, coordinate conversions, Ristretto encoding and decoding, variable-base multiplication and both Straus algorithms.
The source representations and their limb bounds remain explicit premises.
The [detailed guide](../Token2022Verification/DEVELOPMENT.md) describes the proved connections, the reused mathematics and the remaining verification obligations.

All libraries belong to the root SolanaLib Lake package.
The public namespaces are `Solanalib.Specs.Curve25519Dalek` and `Solanalib.Math.Curve25519Dalek`.
Executable definitions use Lean and Std, and mathematical proofs also use the pinned Mathlib.
Run the following commands from the repository root:

```sh
lake build Solanalib.Specs.Curve25519Dalek SolanalibTest.Specs.Curve25519Dalek
just test-math
```

Copyright (c) 2026 Harmonic.
The central notices preserve attribution for the inherited material.
