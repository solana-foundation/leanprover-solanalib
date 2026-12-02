import Solanalib.Math.SolanaZkSdk.CiphertextCommitmentEquality
import Solanalib.Math.SolanaZkSdk.SigmaCommon

/-!
# Exact honest acceptance and completeness failures

`HonestData` specifies the source announcement and response formulas for unrestricted
nonces. It contains no guard and admits identity encodings. Direct compression and
decompression correctness derive the decoding facts; identity conditions occur only
on the result side of the acceptance classification.

The unchanged verifier rejects a zero secret nonce or a cancelled announcement even
though `algebraic_completeness` proves all documented equations. In particular, separately
requiring all three nonces to be nonzero would neither describe the exact accepted set
nor prevent cancellation. Prover randomness, key erasure and secret leakage are outside
these verifier statements.
-/

namespace Solanalib.Math.SolanaZkSdk.CiphertextCommitmentEquality

open Curve25519Dalek
open Solanalib.Specs.SolanaZkSdk
open Solanalib.Specs.Curve25519Dalek
open CiphertextCommitmentEqualityProof

/-- Honest point encodings and scalar values, without identity or nonce restrictions.
The challenge is the total source transcript prefix; rejecting paths may stop before drawing it. -/
structure HonestData (proof : CiphertextCommitmentEqualityProof) (parameters : Parameters)
    (c s x r ys yx yr : ZMod L) : Prop where
  Y0 : EncodedPoint proof.Y0 (ys • parameters.P)
  Y1 : EncodedPoint proof.Y1 (yx • parameters.G + ys • parameters.D)
  Y2 : EncodedPoint proof.Y2 (yx • parameters.G + yr • parameters.H)
  zs : scalarToField proof.zs = c * s + ys
  zx : scalarToField proof.zx = c * x + yx
  zr : scalarToField proof.zr = c * r + yr

/-- The seven implemented guards, interpreted using the honest point formulas.
This predicate describes the conclusion of a classification; it is not part of honesty. -/
def HonestGuardConditions (parameters : Parameters) (ys yx yr : ZMod L) : Prop :=
  parameters.P ≠ 0 ∧ parameters.Cct ≠ 0 ∧ parameters.D ≠ 0 ∧ parameters.Ccomm ≠ 0 ∧
    ys • parameters.P ≠ 0 ∧ yx • parameters.G + ys • parameters.D ≠ 0 ∧
    yx • parameters.G + yr • parameters.H ≠ 0

/-- With a nonzero ElGamal generator, exactly these six semantic conditions remain. -/
def HonestConditions (parameters : Parameters) (ys yx yr : ZMod L) : Prop :=
  parameters.Cct ≠ 0 ∧ parameters.D ≠ 0 ∧ parameters.Ccomm ≠ 0 ∧ ys ≠ 0 ∧
    yx • parameters.G + ys • parameters.D ≠ 0 ∧
    yx • parameters.G + yr • parameters.H ≠ 0

/-- Compression correctness translates every byte guard, including the zero encoding. -/
theorem honest_guards_iff (proof : CiphertextCommitmentEqualityProof) (input : Input)
    (parameters : Parameters) (ys yx yr : ZMod L)
    (repP : RistrettoRep input.pubkey parameters.P)
    (repCct : RistrettoRep input.ciphertextCommitment parameters.Cct)
    (repD : RistrettoRep input.handle parameters.D)
    (repCcomm : RistrettoRep input.commitment parameters.Ccomm)
    (encoded0 : EncodedPoint proof.Y0 (ys • parameters.P))
    (encoded1 : EncodedPoint proof.Y1 (yx • parameters.G + ys • parameters.D))
    (encoded2 : EncodedPoint proof.Y2 (yx • parameters.G + yr • parameters.H)) :
    Guards proof input ↔ HonestGuardConditions parameters ys yx yr := by
  simp only [Guards, publicIdentity, Bool.or_eq_false_iff]
  simp only [Bool.eq_false_iff, ne_eq,
    ristretto_is_identity_iff repP, ristretto_is_identity_iff repCct,
    ristretto_is_identity_iff repD, ristretto_is_identity_iff repCcomm,
    sigma_is_identity_encoding_of_encoded encoded0,
    sigma_is_identity_encoding_of_encoded encoded1,
    sigma_is_identity_encoding_of_encoded encoded2, HonestGuardConditions, and_assoc]

/-- **D:** exact direct acceptance for all honest nonces, with no generator nonzero premise.
The seven semantic conditions are necessary and sufficient, and appear only in the result. -/
theorem honest_verify_iff (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCommitmentEqualityProof) (input : Input) (state : transcript.State)
    (parameters : Parameters) (represented : Represented parameters generators input)
    (zsValid : proof.zs.WF) (s x r ys yx yr : ZMod L)
    (witness : Witness parameters s x r)
    (honest : HonestData proof parameters (challenge transcript proof input state) s x r ys yx yr) :
    (verifyDirect transcript generators proof input state).1 = .ok () ↔
      HonestGuardConditions parameters ys yx yr := by
  obtain ⟨Y0, decode0, rep0⟩ := encoded_point_decode honest.Y0
  obtain ⟨Y1, decode1, rep1⟩ := encoded_point_decode honest.Y1
  obtain ⟨Y2, decode2, rep2⟩ := encoded_point_decode honest.Y2
  rw [verify_ok_iff_folded transcript generators proof input state parameters represented
    Y0 Y1 Y2 (ys • parameters.P) (yx • parameters.G + ys • parameters.D)
    (yx • parameters.G + yr • parameters.H) decode0 decode1 decode2 rep0 rep1 rep2 zsValid]
  have equations := algebraic_completeness parameters s x r witness
    (challenge transcript proof input state) ys yx yr
  have residual := documented_folded parameters (ys • parameters.P)
    (yx • parameters.G + ys • parameters.D) (yx • parameters.G + yr • parameters.H)
    _ (weight transcript proof input state) _ _ _ equations
  rw [honest.zs, honest.zx, honest.zr, residual]
  simpa only [and_true] using
    honest_guards_iff proof input parameters ys yx yr represented.P represented.Cct
      represented.D represented.Ccomm honest.Y0 honest.Y1 honest.Y2

/-- The key equation supplies the public-key guard when the actual generator is nonzero. -/
theorem key_nonzero (parameters : Parameters) (s : ZMod L)
    (key : s • parameters.P = parameters.H) (generatorNonzero : parameters.H ≠ 0) :
    parameters.P ≠ 0 := by
  intro zero
  apply generatorNonzero
  simpa only [zero, smul_zero] using key.symm

/-- The derived public-key guard makes the first announcement condition exactly `ys ≠ 0`. -/
theorem honest_conditions_iff (parameters : Parameters) (s ys yx yr : ZMod L)
    (key : s • parameters.P = parameters.H) (generatorNonzero : parameters.H ≠ 0) :
    HonestGuardConditions parameters ys yx yr ↔ HonestConditions parameters ys yx yr := by
  have nonzero := key_nonzero parameters s key generatorNonzero
  simp [HonestGuardConditions, HonestConditions, smul_eq_zero, nonzero]

/-- **D, nonzero generator:** the key guard is derived and all remaining failures are explicit.
There is no separate assumption that either opening nonce or value nonce is nonzero. -/
theorem honest_verify_iff_nonzero_generator (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : CiphertextCommitmentEqualityProof)
    (input : Input) (state : transcript.State) (parameters : Parameters)
    (represented : Represented parameters generators input) (zsValid : proof.zs.WF)
    (s x r ys yx yr : ZMod L) (witness : Witness parameters s x r)
    (honest : HonestData proof parameters (challenge transcript proof input state) s x r ys yx yr)
    (generatorNonzero : parameters.H ≠ 0) :
    (verifyDirect transcript generators proof input state).1 = .ok () ↔
      HonestConditions parameters ys yx yr :=
  (honest_verify_iff transcript generators proof input state parameters represented zsValid
    s x r ys yx yr witness honest).trans
      (honest_conditions_iff parameters s ys yx yr witness.1 generatorNonzero)

/-- **Completeness gap:** the honest first announcement with zero nonce is always rejected.
The other proof fields and public inputs are unrestricted. -/
theorem zero_secret_nonce_rejects (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCommitmentEqualityProof) (input : Input) (state : transcript.State)
    (P : Edwards.RistrettoGroup) (ys : ZMod L)
    (encoded : EncodedPoint proof.Y0 (ys • P)) (zeroNonce : ys = 0) :
    (verifyDirect transcript generators proof input state).1 ≠ .ok () := by
  apply verify_reject_of_guard transcript generators proof input state
  refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ?_))))
  exact (sigma_is_identity_encoding_of_encoded encoded).mpr (by simp [zeroNonce])

/-- A cancelled ciphertext announcement rejects even when its individual nonces are nonzero. -/
theorem ciphertext_announcement_cancellation_rejects (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : CiphertextCommitmentEqualityProof)
    (input : Input) (state : transcript.State) (G D : Edwards.RistrettoGroup)
    (ys yx : ZMod L) (encoded : EncodedPoint proof.Y1 (yx • G + ys • D))
    (cancellation : yx • G + ys • D = 0) :
    (verifyDirect transcript generators proof input state).1 ≠ .ok () := by
  apply verify_reject_of_guard transcript generators proof input state
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
    ((sigma_is_identity_encoding_of_encoded encoded).mpr cancellation))))))

/-- A cancelled commitment announcement is rejected with no conditions on the other inputs. -/
theorem commitment_announcement_cancellation_rejects (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : CiphertextCommitmentEqualityProof)
    (input : Input) (state : transcript.State) (G H : Edwards.RistrettoGroup)
    (yx yr : ZMod L) (encoded : EncodedPoint proof.Y2 (yx • G + yr • H))
    (cancellation : yx • G + yr • H = 0) :
    (verifyDirect transcript generators proof input state).1 ≠ .ok () := by
  apply verify_reject_of_guard transcript generators proof input state
  exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
    ((sigma_is_identity_encoding_of_encoded encoded).mpr cancellation))))))

/-- A specified generator relation gives an explicit cancellation with all three nonces nonzero.
This is an algebraic example, not a method for computing the discrete logarithm of `H`. -/
theorem nonzero_nonces_can_cancel (G H : Edwards.RistrettoGroup) (coefficient : ZMod L)
    (generatorRelation : H = coefficient • G) (generatorNonzero : H ≠ 0) :
    (1 : ZMod L) ≠ 0 ∧ coefficient ≠ 0 ∧ (-1 : ZMod L) ≠ 0 ∧
      coefficient • G + (-1 : ZMod L) • H = 0 := by
  refine ⟨one_ne_zero, ?_, neg_ne_zero.mpr one_ne_zero, ?_⟩
  · intro zero
    apply generatorNonzero
    simpa [zero] using generatorRelation
  · rw [generatorRelation]
    module

end Solanalib.Math.SolanaZkSdk.CiphertextCommitmentEquality
