# Mathematical contributions and reuse

This development extends an existing proved mathematical foundation. It retains
the Dalek field, curve, group-order and Ristretto quotient mathematics, adapts
existing operation and protocol proofs, and proves their connections to the
direct Lean implementations and concrete verifier checks.

The adopted material includes the existing Dalek and protocol mathematics and
[PrimeCert at `f699a3e5d3efb381b9ddfb61a1ca51be25f456bd`](https://github.com/b-mehta/PrimeCert/tree/f699a3e5d3efb381b9ddfb61a1ca51be25f456bd).
[Dalek provenance](../Math/provenance.json) and [verifier provenance](provenance.json) record
85 mathematical adoption records across 59 destination files.
Each record identifies the reviewed destination by its hash and preserves any source notice.
The PrimeCert records additionally identify the public source revision and file hash.

## Extent of adaptation

Review of the 91 mathematical Lean files gives this descriptive breakdown:

| Category | Files | What is counted |
| --- | ---: | --- |
| Chiefly retained mathematics | 19 | Nine core Dalek math modules, seven PrimeCert support modules and three protocol algebra/coefficient-recovery modules. Namespace, formatting and compatibility changes do not make their proofs new mathematics. |
| Substantially adapted proofs | 40 | Thirty-three Dalek operation/math modules and seven protocol modules combining inherited arguments with direct implementation or expanded verifier results. |
| New extension modules | 32 | Thirty proof modules and two aggregate import roots without a directly adopted source recorded in the provenance manifest. These depend on the retained and adapted mathematics. |

These counts classify files by their use of existing mathematics.
The counts describe mathematical reuse at file granularity.
Dependencies between files contribute further mathematical support.

## Inherited results

The [field constants and finite-field lemmas](../Math/Solanalib/Math/Curve25519Dalek/Basic.lean),
[primality certificates](../Math/Solanalib/Math/Curve25519Dalek/PrimeCerts.lean),
[Edwards group laws](../Math/Solanalib/Math/Curve25519Dalek/Edwards/Curve.lean),
[torsion calculations](../Math/Solanalib/Math/Curve25519Dalek/Edwards/EightTorsion.lean),
[halving criterion](../Math/Solanalib/Math/Curve25519Dalek/Edwards/Halving.lean),
[group order](../Math/Solanalib/Math/Curve25519Dalek/Edwards/Order.lean) and
[Ristretto quotient](../Math/Solanalib/Math/Curve25519Dalek/Ristretto/Group.lean) are
substantial retained proofs. Existing Montgomery, field-arithmetic, recoding,
coordinate and encoding arguments also underpin the adapted operation modules.
The protocol development incorporates witness relations,
acceptance equations, completeness, special soundness, batching and equation
recovery. For example, [public-key validity](Solanalib/Math/SolanaZkSdk/PubkeyValidity.lean)
contains completeness, special-soundness and scalar-injectivity lemmas;
[ciphertext–ciphertext equality](Solanalib/Math/SolanaZkSdk/CiphertextCiphertextEquality.lean)
contains witness extraction and algebraic completeness/soundness.
[Vandermonde recovery](Solanalib/Math/SolanaZkSdk/Vandermonde.lean) retains the
existing four coefficient-recovery proofs.

## Extension work

The operation proofs connect the actual direct Lean field, scalar and coordinate
operations to the retained mathematics. Adaptations include the source carry
chains, wrapping arithmetic, byte packing, recoding and representation bounds.
The proofs follow the actual lookup-table writes and the distinct
[variable-time Straus](../Math/Solanalib/Math/Curve25519Dalek/StrausGeneric.lean),
[constant-time Straus](../Math/Solanalib/Math/Curve25519Dalek/ConstantTimeStraus.lean) and
[variable-base](../Math/Solanalib/Math/Curve25519Dalek/VariableBase.lean) multiplication
loops. Their group interpretations are proved implementation theorems.

The [encoding](../Math/Solanalib/Math/Curve25519Dalek/RistrettoEncoding.lean) and
[roundtrip](../Math/Solanalib/Math/Curve25519Dalek/RistrettoRoundtrip.lean) developments
combine adapted compression/decoding geometry with the direct field operations.
They prove same-quotient roundtrip and compressed identity equivalence, including
identity and torsion representatives. These laws allow the verifier proofs to
derive actual byte-level identity guards from mathematical point values.

The concrete A–D results cover all nine sigma verifiers. They follow the
implemented checks and transcript order and use the proved Dalek operations.
The honest-data results characterize acceptance exactly, exposing rejected
zero-nonce and cancellation cases through explicit conditions in their
conclusions. See the [theorem catalog](VERIFIERS.md) for the precise results
and boundaries, including the distinction between algebraic completeness and
actual verifier acceptance. The executable implementations, tests and source
comparisons are additional work outside the mathematical file counts above.

## Attribution

The Foundation sources retain their original Beneficial AI Foundation notices
and named authors. PrimeCert retains the credits to Kenny Lau and Bhavik Mehta.
The exact individual author lines, including their original spellings and file associations, are preserved in the [Dalek notices](../Math/NOTICE.md) and [verifier notices](NOTICE.md).
The [Dalek notice archive](../Math/notices.json) and [verifier notice archive](notices.json) map each notice to its source file.
The provenance manifests identify the reviewed files and the adopted mathematical arguments.

The Harmonic attribution covers the new implementation and proof work and the substantial adaptations.
Original copyright and authorship records remain associated with the inherited material.
