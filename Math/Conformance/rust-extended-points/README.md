# Extended point comparison drivers

Run from the repository root, using a new evidence directory:

```sh
python3.12 Math/Conformance/run-extended-points.py \
  --evidence-dir .lake/zk-extended-points-expanded
```

The corpus is deterministic. Defaults are one recorded seed, 128 random cases per
core MSM length, 64 raw-point origins with up to eight equivalent representations
each, and 32 operation sequences of length 128. Configure a larger run with
`--random-cases`, `--raw-cases`, `--sequence-cases`, `--sequence-length`, and
`--max-explicit-length`. Repeat `--seed` to combine independent seeded corpora.
Identical operation/input triples are removed, so the manifest counts distinct
input cases. `--lean-jobs` controls independent replay shards, defaulting to four.
Use `--reuse-corpus <earlier-evidence-directory>` to replay exactly the frozen TSV
and raw catalog after a source change. Their recorded hashes are checked, raw
validity is independently rechecked, and generation parameters are inherited from
that corpus. The new manifest records the original data and checkpoint hashes.

Core MSM lengths are 0, 1, 3, 6, 10, 11, 12, 13 and 14. Additional lengths cover
radix boundaries, 188/189/190/191 around the public dispatch threshold, and seeded
arbitrary lengths. Other cases cover every scalar bit boundary through bit 252,
signed-digit/carry boundaries, scalar reduction, cancellation, repeated points,
zero weights, identity/torsion representatives, variable-base multiplication,
addition and subtraction. Sequence accumulators retain intermediate coordinates.

Three implementations compute compressed bytes and identity observations:

* The unchanged registry Dalek 4.1.3 public API handles ordinary input recipes.
* A separate test binding handles all recipes, including raw coordinates and
  explicit calls to the original internal width-5 Straus implementation.
* The compiled `solanalib-zk-extended-point-replay` executable runs the direct Lean
  operations. Independent prime-field Edwards arithmetic supplies expected values.

The binding and Lean also emit all twenty literal output-coordinate limbs. These
must agree exactly, separately from agreement with independent compressed/group
results. This checks the selected source representation choices as well as values.

The independent reference uses homogeneous complete addition and binary scalar
multiplication, with affine inputs/outputs. Before generating fixtures it is
cross-checked against the existing affine addition/binary multiplication reference
on identity, a decoded basepoint, and a nonzero Edwards torsion representative.

The binding copies every original package file byte-for-byte from the authenticated
Dalek crate. Its generated crate root has the exact original `src/lib.rs` prefix,
followed by module declarations and a test entry point. The original module bodies
remain unchanged. `raw-binding.rs` uses existing `pub(crate)` coordinate fields,
`FieldElement51::from_limbs`, and the Ristretto wrapper constructor. It contains no
unsafe code, transmute or layout cast. The generated package uses the same resolved
dependency versions, serial u64 backend, release arithmetic and Rust `1.98.1`,
the compiler pinned by the assessed Agave 4.4.2 release.
Its source identities and generated suffix are recorded.

Raw representatives are projective scalings of independently decoded points or
their recorded public-operation results. Equivalent limb representations add
multiples of the prime and move radix carries. The generator verifies every limb
is below `2^53`, `Z ≠ 0`, the Edwards equation, and `X * Y = Z * T` in the prime
field; it also verifies recovery of the recorded affine origin. This construction
preserves membership in the valid Ristretto lift. The native binding separately
checks the bound, nonzero Z and the original Edwards validity predicate. Evidence
counts unique representatives, limbs and coordinates actually reaching `2^52`,
and includes the maximum limb. These raw tests go beyond public compressed inputs.

`vt-*` uses the public dispatcher only below 190 terms. `straus-*` calls the exact
original internal width-5 implementation at every tested length. At 190 terms the
public dispatcher selects Pippenger; these explicit Straus tests do not claim to
reproduce that dispatch. `ct-*` uses the original constant-time MSM API.

Each TSV row contains `id`, `operation`, `left`, `right`, and `expected`. Operations
are `observe`, `add`, `sub`, `mul-canonical`, `mul-reduce`, `vt-canonical`,
`vt-reduce`, `ct-canonical`, `ct-reduce`, `straus-canonical`, and `straus-reduce`.
All native and Lean drivers ignore the expected column. Point recipes are:

| Recipe | Construction |
|---|---|
| `d/<point>` | Decode a canonical compressed point. |
| `a/<left>/<right>` | Decode and add two points. |
| `s/<left>/<right>` | Decode and subtract two points. |
| `m/<point>/<scalar>` | Decode and multiply by a canonical scalar. |
| `t/<point>` | Multiply by `-Scalar::ONE`, then add the original point. |
| `r/<limbs>` | Construct the twenty decimal limbs, separated by dots, in X/Y/Z/T order. |
| `q/<point>/<steps...>` | Start at a decoded point and retain every intermediate representation. |
| `qr/<limbs>/<steps...>` | Start at validated raw coordinates and retain intermediates. |

Sequence steps are `a:<point>`, `s:<point>`, `m:<canonical scalar>`, or
`r:<reducing scalar>`. Point/scalar encodings are 32-byte little-endian hex. MSM
lists are comma-separated, with `-` denoting the empty list. High-bit scalar bytes
use public modular reduction; unsupported stored scalars are not injected.

Both native references run twice. The comparator rejects altered, missing and
unexpected group results, and separately rejects a changed coordinate limb with
unchanged compressed bytes and identity observation. Poisoned expected columns are
replayed through all three
drivers. Evidence records the frozen fixtures, outputs, compiler identities,
compiled binaries/modules, original/generated source hashes, source archive
checksums, case coverage, raw representation catalog and measured runtime.

These are finite returned-value comparisons. They establish neither timing
properties nor general Rust equivalence or an authenticated source-call profile.
