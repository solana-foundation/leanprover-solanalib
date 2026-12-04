# Dalek mathematics and direct verifier proofs

This layer incorporates the Dalek mathematics and proves A–D for all nine direct non-Bulletproof sigma verifiers. The implementation follows the Rust checks, transcript order and Dalek algorithms. The [theorem catalog](VERIFIERS.md) gives the exact statements, necessary hypotheses and verification boundaries.

Honest algebra admits every nonce. The D theorems characterize actual acceptance exactly and prove rejection for the honest zero and cancellation cases excluded by the Rust guards. Each of the nine verifiers rejects some honestly constructed proof data.

The current source target is SDK 8.0.1 as selected by Agave 4.4.2, with the unchanged Dalek 4.1.3 serial u64 algorithms. The [deployment review](Evidence/zk-verifier-deployment-review.md) records its connection to current mainnet Token-2022 11.1.0 and the limits of that connection. The executable implementation is in [solanalib-specs](../packages/solanalib-specs/source-notes/functional-zk-verifiers.md). It uses Lean and Std. These separate proof libraries may import that implementation and the pinned Mathlib; executable model libraries cannot import this layer.

## Direct implementation proofs

| Implementation connection | Checked result |
| --- | --- |
| [ScalarBridge](../Math/Solanalib/Math/Curve25519Dalek/ScalarBridge.lean), [ScalarArithmetic](../Math/Solanalib/Math/Curve25519Dalek/ScalarArithmetic.lean), [ScalarMontgomery](../Math/Solanalib/Math/Curve25519Dalek/ScalarMontgomery.lean), [ScalarBytes](../Math/Solanalib/Math/Curve25519Dalek/ScalarBytes.lean), [ScalarReduction](../Math/Solanalib/Math/Curve25519Dalek/ScalarReduction.lean) and [ScalarOperations](../Math/Solanalib/Math/Curve25519Dalek/ScalarOperations.lean) | Radix interpretation, bounded convolution, wrapping subtraction, the Montgomery carry chain, byte packing/unpacking, canonical reduction, negation and the stored-byte add/subtract/multiply operations. Multiplication handles arbitrary 32-byte operands. |
| [ScalarWide](../Math/Solanalib/Math/Curve25519Dalek/ScalarWide.lean) and [ScalarConstructors](../Math/Solanalib/Math/Curve25519Dalek/ScalarConstructors.lean) | Exact modular value and canonicality for arbitrary 64-byte reduction and for the source eight-write `u64` constructor. |
| [FieldBridge](../Math/Solanalib/Math/Curve25519Dalek/FieldBridge.lean), [FieldArithmetic](../Math/Solanalib/Math/Curve25519Dalek/FieldArithmetic.lean), [FieldProduct](../Math/Solanalib/Math/Curve25519Dalek/FieldProduct.lean), [FieldMultiplication](../Math/Solanalib/Math/Curve25519Dalek/FieldMultiplication.lean) and [FieldSquaring](../Math/Solanalib/Math/Curve25519Dalek/FieldSquaring.lean) | The actual serial u64 field operations preserve their bounded representations and have the stated prime-field values. This includes weak reduction and the specialized squaring algorithm. |
| [FieldEncoding](../Math/Solanalib/Math/Curve25519Dalek/FieldEncoding.lean), [FieldDecoding](../Math/Solanalib/Math/Curve25519Dalek/FieldDecoding.lean), [FieldLogic](../Math/Solanalib/Math/Curve25519Dalek/FieldLogic.lean), [FieldPowers](../Math/Solanalib/Math/Curve25519Dalek/FieldPowers.lean), [FieldSqrt](../Math/Solanalib/Math/Curve25519Dalek/FieldSqrt.lean) and [FieldSqrtComplete](../Math/Solanalib/Math/Curve25519Dalek/FieldSqrtComplete.lean) | Canonical field serialization, low-255-bit parsing, equality/sign checks, the source addition chain and inversion. Inverse-square-root soundness and completeness connect the actual root checks to encoding and decoding. |
| [CoordinateBridge](../Math/Solanalib/Math/Curve25519Dalek/CoordinateBridge.lean), [CoordinateDoubling](../Math/Solanalib/Math/Curve25519Dalek/CoordinateDoubling.lean) and [CoordinateAddition](../Math/Solanalib/Math/Curve25519Dalek/CoordinateAddition.lean) | Extended, projective, completed and cached Niels coordinates represent the existing Edwards group; source conversions, doubling, addition and subtraction preserve that interpretation. |
| [ScalarNaf](../Math/Solanalib/Math/Curve25519Dalek/ScalarNaf.lean), [NafLookupTable](../Math/Solanalib/Math/Curve25519Dalek/NafLookupTable.lean), [StrausGeneric](../Math/Solanalib/Math/Curve25519Dalek/StrausGeneric.lean) and [RistrettoMsm](../Math/Solanalib/Math/Curve25519Dalek/RistrettoMsm.lean) | Width-five recoding, odd-multiple lookup tables and all 256 descending columns of variable-time Straus represent the required linear combination at every sigma call length. |
| [ScalarRadix16](../Math/Solanalib/Math/Curve25519Dalek/ScalarRadix16.lean), [LookupTable](../Math/Solanalib/Math/Curve25519Dalek/LookupTable.lean), [ConstantTimeStraus](../Math/Solanalib/Math/Curve25519Dalek/ConstantTimeStraus.lean) and [VariableBase](../Math/Solanalib/Math/Curve25519Dalek/VariableBase.lean) | The separate radix-16 constant-time MSM and unrolled variable-base multiplication retain their source algorithms and have proved group interpretations. |
| [RistrettoDecoding](../Math/Solanalib/Math/Curve25519Dalek/RistrettoDecoding.lean), [RistrettoEncoding](../Math/Solanalib/Math/Curve25519Dalek/RistrettoEncoding.lean), [RistrettoRoundtrip](../Math/Solanalib/Math/Curve25519Dalek/RistrettoRoundtrip.lean) and [RistrettoOperations](../Math/Solanalib/Math/Curve25519Dalek/RistrettoOperations.lean) | Successful decompression represents a point in `2E / T`; point and compressed-byte identity tests detect zero; compression roundtrips preserve the quotient class, including zero and torsion. Addition, subtraction and scalar/MSM operations have their concrete meanings. |
| [SolanaZkSdk](Solanalib/Math/SolanaZkSdk.lean) | A–D for public-key validity, zero ciphertext, both equality families, both grouped and both batched families, and both branches of percentage with cap. The aggregate imports all final proof roots. |

The variable-time sigma calls all have fewer than 190 points, the Rust threshold for selecting width-five Straus in the chosen backend. Zero ciphertext retains its constant-time six-term call. Batching uses the distinct variable-base multiplication path before the inner grouped verifier. The mathematical group sums are proved interpretations of those implemented algorithms.

## Proof boundaries

A derives announcement decoding from acceptance. Recovering every documented equation requires one, two, three or four accepting executions, depending on the family; the multi-execution cases fix the primary challenge and use distinct folding weights. Batched cases also fix the instance challenge. B retains the implemented guards on arbitrary proof data. C rejects guarded identities without unrelated validity premises. D puts the necessary semantic exclusions in its conclusion. See the [catalog](VERIFIERS.md) for the precise theorem names and conditions.

The point, identity, scalar, multiscalar and encoding laws used here are proved implementation lemmas. Representation invariants remain explicit and separate from protocol guards. Extended and projective point inputs admit field limbs below `2^53`. Cached Niels coordinates allow `2^54`; field multiplication and squaring establish the stronger `2^52` output guarantees. The operation, compression and A–D proofs use these explicit bounds. Establishing the representation premises for every Rust producer remains an additional obligation. `EncodedPoint` admits identity.

Merlin/STROBE transitions and already constructed Pedersen generators remain inputs. The deterministic zero-ciphertext constructor with a supplied nonce is additionally modeled and proved; complete prover execution, random sampling, challenge distribution, Fiat–Shamir security, timing and memory erasure remain outside these statements. The theorems concern direct Lean definitions, with source correspondence reviewed and tested separately. They do not establish universal Rust-body equivalence. Bulletproofs and the range verifier are outside this extension.

The [abstract pubkey bridge](Solanalib/Math/SolanaZkSdk/PubkeyBridge.lean) remains available for arbitrary point backends under explicit operation laws. The direct A–D theorems use the proved concrete Dalek operations.

## Reused mathematics

| Modules | Existing results retained |
| --- | --- |
| [Basic](../Math/Solanalib/Math/Curve25519Dalek/Basic.lean) and [PrimeCerts](../Math/Solanalib/Math/Curve25519Dalek/PrimeCerts.lean) | The constants `p`, `L`, Montgomery radix `R`, primality certificates, Montgomery cancellation, square roots and sign normalization. |
| [Edwards/Curve](../Math/Solanalib/Math/Curve25519Dalek/Edwards/Curve.lean), [Projective](../Math/Solanalib/Math/Curve25519Dalek/Edwards/Projective.lean), [Basepoint](../Math/Solanalib/Math/Curve25519Dalek/Edwards/Basepoint.lean), [EightTorsion](../Math/Solanalib/Math/Curve25519Dalek/Edwards/EightTorsion.lean), [Halving](../Math/Solanalib/Math/Curve25519Dalek/Edwards/Halving.lean) and [Order](../Math/Solanalib/Math/Curve25519Dalek/Edwards/Order.lean) | Complete Edwards addition, abelian group laws, basepoint and torsion calculations, doubling-image criterion and group order `8 * L`. The projective ladder remains a mathematical proof device. |
| [Ristretto/Group](../Math/Solanalib/Math/Curve25519Dalek/Ristretto/Group.lean) | The quotient `2E / T`, order `L`, and its `ZMod L` scalar action. |
| [SolanaZkSdk](Solanalib/Math/SolanaZkSdk.lean) protocol algebra and [Vandermonde](Solanalib/Math/SolanaZkSdk/Vandermonde.lean) | Existing witness relations, documented equations, honest-formula completeness, batch linearity, special soundness and distinct-weight equation recovery are retained or adapted. |

## Provenance and compatibility

[Dalek provenance](../Math/provenance.json) and [verifier provenance](provenance.json) record the adopted mathematical arguments and reviewed destination hashes.
The public PrimeCert source records include the immutable repository revision and file hashes.
Exact original notices and named authors are retained centrally in [Dalek notices](../Math/NOTICE.md) and [verifier notices](NOTICE.md), with file mappings and exact text in the [Dalek notice archive](../Math/notices.json) and [verifier notice archive](notices.json).
The [contribution record](CONTRIBUTIONS.md) describes retained mathematics, substantially adapted proofs and new extensions.

The adopted modules use the existing solanalib Lean 4.34.0 and Mathlib pins.
The module paths and namespaces separate the mathematics from the executable crate models.
The concrete operation proofs connect the mathematical representations to the direct Lean implementations.

The small [PrimeCert support closure](../Math/Solanalib/Math/Curve25519Dalek/PrimeCertSupport/Pocklington.lean) comes from revision `f699a3e5d3efb381b9ddfb61a1ca51be25f456bd`. Its support proof about congruence through prime factors requires a nonzero modulus because Mathlib 4.34 assigns multiplicity zero to a zero argument; the Pocklington proof supplies that premise. The closure includes the seven small-prime facts used by the certificates. Certificate elaborators construct terms checked by Lean under the repository dependency pins.

## Checking

```sh
just test-math
```

This fetches the required cache for the pinned Mathlib, builds both mathematical libraries with warnings as errors, checks adoption hashes and centrally preserved notices, and audits all owned declarations by their defining module. Private declarations, generated declarations and certificate support are included. Only `propext`, `Classical.choice` and `Quot.sound` are permitted.

The [report](Report/README.md) is maintained as Markdown with links to the Lean sources in this checkout.
After editing it, run the following command from the repository root to check the quoted statements, source hashes, specification copies and local links:

```sh
python3.12 Token2022Verification/Report/check.py
```

The completed aggregate audit checked 2,596 owned declarations, including 2,062 theorems, across 91 modules. It verified 85 adoption records across 59 destination files. The [native comparisons](Conformance/README.md) cover scalar, encoding, both MSM algorithms, variable-base point operations and all nine original SDK verifier bodies, including actual Merlin transcript replay. These finite comparisons complement the Lean proofs; they do not establish general Rust-body equivalence or a source-call build profile.
