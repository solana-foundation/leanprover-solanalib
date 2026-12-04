# Direct verifier results

All nine non-Bulletproof sigma verifiers have A–D results over the direct Lean implementations. The assessed Rust is unchanged. The direct Dalek algorithms have proved mathematical interpretations, including both multiscalar algorithms. D includes unrestricted honest randomness and characterizes exactly which honest inputs the verifier accepts. It does not assert universal honest acceptance: that assertion is false for each of these nine Rust verifiers.

The assessed source is **SDK 8.0.1** at `509d67bb656a61f1be121a66afebb4338401ffb0`, selected by Agave 4.4.2.
The Agave release lock selects Dalek **4.1.3**; the standalone SDK repository lock selects 4.2.0.
The direct operation proofs cover the **4.1.3 serial u64** backend.

The observed mainnet Token-2022 artifact matches a build attestation for **11.1.0** at `8867f751c0f69367ba03af4f85510b5611989491`.
The token program and the native ZK builtin containing these verifiers are separate components.
The [deployment review](Evidence/zk-verifier-deployment-review.md) records the observed artifact, source attribution and limits of the runtime evidence.
Immutable source identities and adopted mathematics are recorded in [provenance.json](../Math/provenance.json) and the [source note](../packages/solanalib-specs/source-notes/functional-zk-verifiers.md); inherited notices and named credits are retained centrally in [NOTICE.md](../Math/NOTICE.md).

## Meaning of A–D

| Result | Statement and material conditions |
| --- | --- |
| A, one execution | Acceptance supplies successful announcement decoding, all reached guards and the exact folded equation at the observed challenges. Public points and the required stored scalars have the representation invariants below. Announcement decoding is derived, not assumed. |
| A, documented equations | At fixed proof and public data, the indicated number of accepting executions at pairwise distinct folding weights and a common primary challenge recovers every documented equation. Batched verification also fixes the instance challenge. |
| B | The documented equations imply acceptance under exactly the implemented guards, with represented public points, the required stored scalar invariants and successfully decoded announcements. Encoded versions derive decoding from compression. |
| C | Any implemented identity guard forces rejection. Raw guard theorems leave the remaining inputs unrestricted; describing the exact first error and reached state additionally requires its preceding path conditions. |
| D | The witness and honest announcement/response formulas satisfy the documented equations for all nonces. With valid encodings and the stated representation invariants, actual acceptance is equivalent to the explicit conditions below. Separate theorems prove rejected zero and cancellation cases. |

The multi-execution premise in A is substantive. One folded equation need not imply its component equations, and the proof does not construct a Fiat–Shamir rewinding experiment. A folding weight may be zero. B and D require no nonzero primary challenge, folding weight or batch challenge. Batched A recovers the equations for the combined instance at the fixed challenge; it does not separate both original instances from one such challenge.

The namespace prefix for the mathematical declarations below is `Solanalib.Math.SolanaZkSdk`. Each linked file gives the literal checked signatures.

| Family / namespace | A: documented equations | B | Accepting executions for A |
| --- | --- | --- | ---: |
| `PubkeyValidity` | [PubkeyDirect](Solanalib/Math/SolanaZkSdk/PubkeyDirect.lean): `verify_direct_pointA` | [PubkeyCompleteness](Solanalib/Math/SolanaZkSdk/PubkeyCompleteness.lean): `verify_direct_pointB` | 1 |
| `ZeroCiphertext` | [ZeroCiphertextDirect](Solanalib/Math/SolanaZkSdk/ZeroCiphertextDirect.lean): `verify_direct_pointA` | [ZeroCiphertextHonest](Solanalib/Math/SolanaZkSdk/ZeroCiphertextHonest.lean): `verify_direct_pointB` | 2 |
| `CiphertextCommitmentEquality` | [CiphertextCommitmentEquality](Solanalib/Math/SolanaZkSdk/CiphertextCommitmentEquality.lean): `verify_direct_pointA_three` | Same file: `verify_direct_pointB` | 3 |
| `CiphertextCiphertextEquality` | [CiphertextCiphertextEqualityDirect](Solanalib/Math/SolanaZkSdk/CiphertextCiphertextEqualityDirect.lean): `verify_direct_pointA_four` | Same file: `verify_direct_pointB` | 4 |
| `GroupedValidity2` | [GroupedValidity2](Solanalib/Math/SolanaZkSdk/GroupedValidity2.lean): `verify_pointA` | Same file: `verify_pointB` | 3 |
| `GroupedValidity3` | [GroupedValidity3](Solanalib/Math/SolanaZkSdk/GroupedValidity3.lean): `verify_pointA` | Same file: `verify_pointB` | 4 |
| `BatchedGroupedValidity2` | [BatchedGroupedValidity2](Solanalib/Math/SolanaZkSdk/BatchedGroupedValidity2.lean): `accepts_of_verify_ok` | Same file: `verify_ok_of_accepts` | 3 |
| `BatchedGroupedValidity3` | [BatchedGroupedValidity3](Solanalib/Math/SolanaZkSdk/BatchedGroupedValidity3.lean): `verify_pointA` | Same file: `verify_of_accepts` | 4 |
| `PercentageWithCap` | [PercentageWithCapDirect](Solanalib/Math/SolanaZkSdk/PercentageWithCapDirect.lean): `verify_direct_pointA` | [PercentageWithCapHonest](Solanalib/Math/SolanaZkSdk/PercentageWithCapHonest.lean): `verify_direct_pointB` | 3 |

For residuals defined as the documented right side minus the announcement, the ordinary folds are `E_0 + w • E_1 + w^2 • E_2 + …`. Percentage retains the Rust sign `-E_max + w • E_delta + w^2 • E_claimed`. Zero ciphertext retains the six-term constant-time multiscalar call. The other base verifiers use the original variable-time calls, of lengths 3, 10, 11, 12, 13 or 14. All select width-five Straus in the chosen serial backend. Batching retains the separate variable-base scalar multiplication and point addition before calling the internal grouped verifier.

## Exact guards and C results

`P` denotes a public key, `C` a commitment, `D` a handle and `Y` an announcement. Subscripts `f`, `s`, `t` distinguish the first, second and third keys; `lo`, `hi` distinguish batch components. Public-point guards use the implemented point identity test. Announcement guards compare the compressed bytes with the all-zero encoding; a different invalid encoding can pass this guard and later fail decompression.

| Family | Public points required nonidentity | Announcements required nonidentity | C declarations |
| --- | --- | --- | --- |
| Public key | `P` | `Y` | [PubkeyCompleteness](Solanalib/Math/SolanaZkSdk/PubkeyCompleteness.lean): `verify_direct_pointC_key`, `verify_direct_pointC_announcement` |
| Zero ciphertext | `P`, `C`, `D` | `Y_P` | [ZeroCiphertextDirect](Solanalib/Specs/SolanaZkSdk/ZeroCiphertextDirect.lean): `verify_reject_of_public_identity`, `verify_not_ok_of_announcement_identity` |
| Ciphertext–commitment | `P`, `C_ct`, `D`, `C_comm` | `Y_0`, `Y_1`, `Y_2` | [CiphertextCommitmentEquality](Solanalib/Specs/SolanaZkSdk/CiphertextCommitmentEquality.lean): `verify_reject_of_guard` |
| Ciphertext–ciphertext | `P_f`, `P_s`, `C_f`, `D_f` | `Y_0`, `Y_1`, `Y_2`, `Y_3` | [CiphertextCiphertextEquality](Solanalib/Specs/SolanaZkSdk/CiphertextCiphertextEquality.lean): `verify_reject_of_guard` |
| Grouped two | `P_f`, `C` | `Y_0`, `Y_1` | [GroupedValidity2](Solanalib/Specs/SolanaZkSdk/GroupedValidity2.lean): `verify_reject_public`, `verify_reject_announcement` |
| Grouped three | `P_f`, `P_s`, `C` | `Y_0`, `Y_1`, `Y_2` | [GroupedValidity3](Solanalib/Specs/SolanaZkSdk/GroupedValidity3.lean): `verify_reject_of_identity`, `verify_reject_of_identity_announcement` |
| Batched two | `P_f`, `C_lo`, `C_hi` | `Y_0`, `Y_1` | [BatchedGroupedValidity2](Solanalib/Specs/SolanaZkSdk/BatchedGroupedValidity2.lean): `verify_reject_public_identity`, `verify_reject_announcement` |
| Batched three | `P_f`, `P_s`, `C_lo`, `C_hi` | `Y_0`, `Y_1`, `Y_2` | [BatchedGroupedValidity3](Solanalib/Specs/SolanaZkSdk/BatchedGroupedValidity3.lean): `verify_reject_of_identity`, `verify_reject_of_identity_announcement` |
| Percentage | `C_max`, `C_delta`, `C_claimed` | `Y_max`, `Y_delta`, `Y_claimed` | [PercentageWithCap](Solanalib/Specs/SolanaZkSdk/PercentageWithCap.lean): `verifyDirect_reject_public_identity`, `verifyDirect_reject_announcement_identity` |

The Specs declarations have prefix `Solanalib.Specs.SolanaZkSdk`. Zero and equality use namespaces `ZeroCiphertextProof`, `CiphertextCommitmentEqualityProof` and `CiphertextCiphertextEqualityProof`; percentage uses `PercentageWithCapProof`. Grouped and batched namespaces match their family names. These are raw control-flow results and do not import the mathematical layer.

Omitted guards are meaningful. Both points of the second ciphertext may be identity in ciphertext–ciphertext equality. The final auditor key and announcement, and every handle, may be identity in grouped verification. Batched verification guards the two original commitments but permits an identity combined commitment. Both `accepts_with_identity_combination` theorems prove conditional acceptance in that case, given the represented inputs, honest encodings/responses, stated nonzero generators and observed `t = -1`. They do not construct a concrete transcript provider and proof, and the native Merlin corpus does not claim such a fixed-point example. Zero ciphertext permits the identity announcement `Y_D`.

## D: honest data and the completeness gap

Let `F = ZMod L` and let points belong to the actual Ristretto quotient group. `G` and `H` are the represented generators. `y`, `y_s`, `y_x`, `y_r` are nonces; `s`, `x`, `r` are witness scalars. All scalar operations below are in `F`.

Honesty records witness equations, announcement formulas and responses at the designated primary challenge. It contains no source guard. [EncodedPoint](../Math/Solanalib/Math/Curve25519Dalek/RistrettoRepFacts.lean) means that the bytes are the actual compression of a valid representative of the specified group element. It admits zero. [Compression](../Math/Solanalib/Math/Curve25519Dalek/RistrettoEncoding.lean) and [roundtrip](../Math/Solanalib/Math/Curve25519Dalek/RistrettoRoundtrip.lean) theorems derive the byte identity test and successful decoding, including zero and torsion representatives.

Each row below states the exact necessary and sufficient condition for acceptance once the witness, honest formulas and representation premises hold. The public-key, zero and two equality simplifications use the explicit fact `H ≠ 0`. The grouped and batched rows require no extra generator nonzero fact. The percentage row keeps its point expressions unsimplified.

| Family | Exact condition in the conclusion of D | Checked D declaration |
| --- | --- | --- |
| Public key, witness `P = a • H`, announcement `y • H`, response `c * a + y` | `a ≠ 0 ∧ y ≠ 0`. For a consistent keypair with nonzero secret, this reduces to `y ≠ 0`. | [PubkeyCompletenessHonest](Solanalib/Math/SolanaZkSdk/PubkeyCompletenessHonest.lean): `honest_accepts_iff`, `honest_keypair_accepts_iff` |
| Zero ciphertext, witness `s • P = H`, `C = s • D` | `C ≠ 0 ∧ y ≠ 0`. For zero-value encryption with opening `r`, this is `r ≠ 0 ∧ y ≠ 0`. | [ZeroCiphertextHonest](Solanalib/Math/SolanaZkSdk/ZeroCiphertextHonest.lean): `verify_direct_honest_iff`, `verify_direct_honest_opening_iff` |
| Ciphertext–commitment, witness `s • P = H`, `C_ct = x • G + s • D`, `C_comm = x • G + r • H` | `C_ct ≠ 0 ∧ D ≠ 0 ∧ C_comm ≠ 0 ∧ y_s ≠ 0 ∧ y_x • G + y_s • D ≠ 0 ∧ y_x • G + y_r • H ≠ 0` | [CiphertextCommitmentEqualityHonest](Solanalib/Math/SolanaZkSdk/CiphertextCommitmentEqualityHonest.lean): `honest_verify_iff_nonzero_generator` |
| Ciphertext–ciphertext, witness `s • P_f = H`, `C_f = x • G + s • D_f`, `C_s = x • G + r • H`, `D_s = r • P_s` | `P_s ≠ 0 ∧ C_f ≠ 0 ∧ D_f ≠ 0 ∧ y_s ≠ 0 ∧ y_r ≠ 0 ∧ y_x • G + y_s • D_f ≠ 0 ∧ y_x • G + y_r • H ≠ 0` | [CiphertextCiphertextEqualityHonest](Solanalib/Math/SolanaZkSdk/CiphertextCiphertextEqualityHonest.lean): `verify_honest_ok_iff_nonzero_generator` |
| Grouped two, witness `C = x • G + r • H`, `D_i = r • P_i` | `P_f ≠ 0 ∧ C ≠ 0 ∧ y_r ≠ 0 ∧ y_r • H + y_x • G ≠ 0` | [GroupedValidity2Honest](Solanalib/Math/SolanaZkSdk/GroupedValidity2Honest.lean): `honest_verify_iff` |
| Grouped three, same witness for three handles | `P_f ≠ 0 ∧ P_s ≠ 0 ∧ C ≠ 0 ∧ y_r ≠ 0 ∧ y_r • H + y_x • G ≠ 0` | [GroupedValidity3](Solanalib/Math/SolanaZkSdk/GroupedValidity3.lean): `honest_verify_iff` |
| Batched two, separate low/high witnesses and responses for `x_lo + t * x_hi`, `r_lo + t * r_hi` | `P_f ≠ 0 ∧ C_lo ≠ 0 ∧ C_hi ≠ 0 ∧ y_r ≠ 0 ∧ y_r • H + y_x • G ≠ 0` | [BatchedGroupedValidity2Honest](Solanalib/Math/SolanaZkSdk/BatchedGroupedValidity2Honest.lean): `honest_verify_iff` |
| Batched three, same two-instance witness for three handles | `P_f ≠ 0 ∧ P_s ≠ 0 ∧ C_lo ≠ 0 ∧ C_hi ≠ 0 ∧ y_r ≠ 0 ∧ y_r • H + y_x • G ≠ 0` | [BatchedGroupedValidity3Honest](Solanalib/Math/SolanaZkSdk/BatchedGroupedValidity3Honest.lean): `honest_verify_iff` |
| Percentage, either honest branch | `C_max ≠ 0 ∧ C_delta ≠ 0 ∧ C_claimed ≠ 0 ∧ Y_max ≠ 0 ∧ Y_delta ≠ 0 ∧ Y_claimed ≠ 0`, with the branch formulas below | [PercentageWithCapHonest](Solanalib/Math/SolanaZkSdk/PercentageWithCapHonest.lean): `verify_direct_honest_iff`, `verify_direct_honest_max_iff`, `verify_direct_honest_eq_iff` |

In the percentage max branch, `C_max = m • G + r_p • H`, `Y_max = y_max • H`, `c_max = c - c_eq`, and `z_max = y_max + c_max * r_p`. The simulated announcements are `Y_delta = z_x • G + z_delta • H - c_eq • C_delta` and `Y_claimed = z_x • G + z_claimed • H - c_eq • C_claimed`.

In the equality branch, `C_delta = x • G + r_delta • H` and `C_claimed = x • G + r_claimed • H`. The simulated announcement is `Y_max = z_max • H - c_max • (C_max - m • G)`. The real announcements are `Y_delta = y_x • G + y_delta • H` and `Y_claimed = y_x • G + y_claimed • H`; the three responses use challenge `c - c_max`. The cap is the actual `UInt64` argument, with its exact scalar conversion proved without a caller-supplied range premise.

Requiring every nonce to be nonzero would still miss cancellations and would incorrectly exclude accepted inputs. For example, the commitment-equality theorem permits zero opening nonce when `y_x • G` is nonzero. Grouped verification permits a zero value nonce, zero opening, zero handles and a zero optional auditor key. The theorems retain the exact point-sum conditions instead of assuming an algebraic independence of `G` and `H` that does not hold in a cyclic group.

The [zero-ciphertext constructor proofs](Solanalib/Math/SolanaZkSdk/ZeroCiphertextConstructor.lean) additionally connect the exact acceptance classification to `createWithNonce`, the direct deterministic source constructor with its nonce supplied. They derive its scalar and announcement representations, prove zero-nonce and zero-opening rejection, and prove `z / c = secret` for zero nonce and nonzero constructor challenge. This establishes the disclosure equation within this constructor model; it does not verify random sampling, complete prover execution or memory erasure. Public-key validity also has `exists_honest_zero_nonce_rejection`, using the actual point and scalar operations and returning the exact validation error and transcript state.

## Representation and remaining boundaries

The exact semantic guard conditions above are separate from raw representation premises:

- Public points and generators interpreted in a theorem satisfy `RistrettoRep`, which includes curve/quotient conditions, a nonzero coordinate denominator and a `2^53` field-limb bound. Identity satisfies this predicate. Field multiplication and squaring establish a `2^52` output bound. Cached Niels coordinates allow `2^54`, accounting for sums of two 53-bit limbs. The source representation predicates remain substantive premises; establishing them for every SDK producer remains an additional obligation.
- The required stored scalar invariants are `z.WF` for public key and zero ciphertext; only `z_s.WF` for the two equality verifiers; `z_r.WF` and `z_x.WF` for grouped/batched verification; and only transmitted `c_max.WF` for percentage. Other stored coefficients are normalized by the actual multiplication code. Scalar nonzero is not a representation invariant. The general proof parser and whole prover are not claimed as verified by these statements.
- D uses actual source compression of the honest group expressions and the stated response formulas. The zero-ciphertext nonce-taking constructor additionally derives those representation premises. The other D results do not claim an implementation proof for every complete constructor.
- [SigmaTranscript](Solanalib/Specs/SolanaZkSdk/SigmaCommon.lean) exposes append and challenge transitions as supplied immutable state operations. Merlin/STROBE and the construction/identification of Pedersen generators remain provider boundaries. Generator nonzero facts used in simplified D statements are explicit. Theorems over observed challenges establish no challenge distribution, zero-knowledge or Fiat–Shamir soundness.
- A total honest transcript-prefix definition can provide the constructor challenge even when the verifier returns before squeezing. Such a value is not described as an observed verifier challenge on that rejected path.

The result concerns returned values and transcript states of the selected functional implementations. Correspondence to deployed execution, other Dalek versions/backends and constant-time security remains unproved. The assessed source bodies, branch order, serialized bytes, scalar evaluation order, error variants and multiscalar argument order were reviewed against the pinned sources; code was not adjusted to obtain easier theorems.

## Checked evidence

The mathematical build passed with the 53-bit point domain. The declaration audit checked **2,596 declarations, including 2,062 theorems, in 91 modules**, permitting `propext`, `Classical.choice` and `Quot.sound`. It checked 85 source-adoption records across 59 destination files. These totals include the reused mathematics and certificate support.

The [native comparison tools](Conformance/README.md) passed **197,131 case observations** with Rust **1.98.1**, the compiler pinned by Agave 4.4.2:

- 127,486 scalar cases across two seeds, covering twelve operations and independent field arithmetic.
- 22,396 compressed-point and three-term multiscalar cases across two seeds, checked against independent affine arithmetic.
- 17,111 extended point cases, including 994 raw representatives. Lean and Rust agree on all twenty output limbs; 9,096 cases also agree with the registry public API.
- 24,138 verifier cases across all nine families and 6,000 proof-parser cases. Coverage includes every guarded and unguarded announcement-identity slot, every announcement-decode position, honest zero-nonce cases and permitted zero inputs.

The verifier harness compiles the original Rust sigma module files byte for byte with Dalek 4.1.3 and the authenticated SDK dependencies selected by Agave. The serial and ordinary host builds each replay the frozen SDK inputs twice. Merlin replay agrees on 218,898 append events, 41,729 challenge events carrying 2,670,656 bytes, and 30,138 final probes. Five negative controls reject altered results, entry stages, observation sets, challenge bytes and final transcript probes. These finite comparisons support correspondence for the tested inputs; universal Rust equivalence and a theorem of Merlin state equality remain additional obligations.

The [validation receipt](Evidence/zk-verifier-validation.json) records the compiler, source identities, inputs and results. The counting unit is one input within a campaign; repeated baseline and boundary inputs across the scalar and point seeds are included in these totals.

To rebuild and audit the mathematical layer, run `just test-math`. The comparison README gives the native commands. Machine evidence and source/binary hashes are generated under ignored `.lake` evidence directories; the source pins, declarations and reproducible tools remain in the development.
