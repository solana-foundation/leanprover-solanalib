# Dalek operation comparisons

These tools compare the direct Lean operations with the pinned Rust implementation of `curve25519-dalek` 4.1.3 serial/u64.
The native compiler is Rust `1.98.1`, as pinned by the assessed Agave 4.4.2 release.
The campaigns cover scalar operations, point decoding and multiscalar multiplication, and extended point operations with literal coordinate comparisons.
The [validation report](../../Token2022Verification/Report/validation.md) records the completed campaign counts and their scope.

Run these commands from the repository root with a fresh evidence directory for each campaign:

```sh
python3.12 Math/Conformance/run-scalars.py --evidence-dir .lake/dalek-scalars
python3.12 Math/Conformance/run-points.py --evidence-dir .lake/dalek-points
python3.12 Math/Conformance/run-extended-points.py --evidence-dir .lake/dalek-extended-points
```

The [full comparison guide](../../Token2022Verification/Conformance/README.md) describes fixture generation, native source authentication, negative controls and reproducibility.
Each runner records the selected source files, native and Lean artifacts, compiler identities and observations in its evidence directory.
The shared support in [run-scalars.py](run-scalars.py) also supplies source and artifact recording for the [verifier comparison](../../Token2022Verification/Conformance/run-verifiers.py).
