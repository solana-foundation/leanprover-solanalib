import Solanalib.Math.SolanaZkSdk.CiphertextCiphertextEqualityDirect
import Solanalib.Math.SolanaZkSdk.SigmaCommon

/-!
# Exact acceptance of honest ciphertext–ciphertext equality data

`HonestData` records only the source announcement and response formulas. It imposes no
identity guard and excludes no nonce. The source compressor and decompressor supply the
byte correspondence. Consequently D is an exact acceptance classification, accompanied
by rejection theorems for the honest cases excluded by the unchanged implementation.

The executable prover and randomness generator are outside this verifier slice. The
challenge is the total honest append/squeeze trace, which remains defined when the
verifier rejects before drawing its own challenge.
-/

namespace Solanalib.Math.SolanaZkSdk.CiphertextCiphertextEquality

open Curve25519Dalek
open Solanalib.Specs.SolanaZkSdk
open Solanalib.Specs.Curve25519Dalek
open CiphertextCiphertextEqualityProof

/-- Honest formulas alone. In particular, encoded zero announcements remain admissible. -/
structure HonestData (parameters : Parameters) (proof : CiphertextCiphertextEqualityProof)
    (s x r ys yx yr c : ZMod L) : Prop where
  Y0 : EncodedPoint proof.Y0 (ys • parameters.Pf)
  Y1 : EncodedPoint proof.Y1 (yx • parameters.G + ys • parameters.Df)
  Y2 : EncodedPoint proof.Y2 (yx • parameters.G + yr • parameters.H)
  Y3 : EncodedPoint proof.Y3 (yr • parameters.Ps)
  zs : scalarToField proof.zs = c * s + ys
  zx : scalarToField proof.zx = c * x + yx
  zr : scalarToField proof.zr = c * r + yr

/-- Interpret just the four public points that are actually guarded. -/
theorem public_guards_iff (input : Input) (Pf Ps Cf Df : Edwards.RistrettoGroup)
    (repPf : RistrettoRep input.firstPubkey Pf)
    (repPs : RistrettoRep input.secondPubkey Ps)
    (repCf : RistrettoRep input.firstCommitment Cf)
    (repDf : RistrettoRep input.firstHandle Df) :
    publicIdentity input = false ↔ Pf ≠ 0 ∧ Ps ≠ 0 ∧ Cf ≠ 0 ∧ Df ≠ 0 := by
  simp only [publicIdentity, Bool.eq_false_iff, Bool.or_eq_true, not_or, ne_eq,
    ristretto_is_identity_iff repPf, ristretto_is_identity_iff repPs,
    ristretto_is_identity_iff repCf, ristretto_is_identity_iff repDf]
  tauto

/-- Honest compression turns every source byte guard into its exact point condition.
This requires neither a witness equation nor any nonzero generator assumption. -/
theorem honest_guards_iff (proof : CiphertextCiphertextEqualityProof) (input : Input)
    (parameters : Parameters) (ys yx yr : ZMod L)
    (repPf : RistrettoRep input.firstPubkey parameters.Pf)
    (repPs : RistrettoRep input.secondPubkey parameters.Ps)
    (repCf : RistrettoRep input.firstCommitment parameters.Cf)
    (repDf : RistrettoRep input.firstHandle parameters.Df)
    (encoded0 : EncodedPoint proof.Y0 (ys • parameters.Pf))
    (encoded1 : EncodedPoint proof.Y1 (yx • parameters.G + ys • parameters.Df))
    (encoded2 : EncodedPoint proof.Y2 (yx • parameters.G + yr • parameters.H))
    (encoded3 : EncodedPoint proof.Y3 (yr • parameters.Ps)) :
    Guards proof input ↔
      parameters.Pf ≠ 0 ∧ parameters.Ps ≠ 0 ∧ parameters.Cf ≠ 0 ∧ parameters.Df ≠ 0 ∧
      ys • parameters.Pf ≠ 0 ∧ yx • parameters.G + ys • parameters.Df ≠ 0 ∧
      yx • parameters.G + yr • parameters.H ≠ 0 ∧ yr • parameters.Ps ≠ 0 := by
  rw [Guards, public_guards_iff input _ _ _ _ repPf repPs repCf repDf,
    sigma_is_identity_encoding_false_of_encoded encoded0,
    sigma_is_identity_encoding_false_of_encoded encoded1,
    sigma_is_identity_encoding_false_of_encoded encoded2,
    sigma_is_identity_encoding_false_of_encoded encoded3]
  tauto

/-- **D:** honest verification succeeds exactly under the displayed source point conditions.
All nonces, openings, messages, challenges and second ciphertexts remain unrestricted.
The conclusion records the completeness gaps rather than making them premises of honesty. -/
theorem verify_honest_ok_iff (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCiphertextEqualityProof) (input : Input) (state : transcript.State)
    (parameters : Parameters) (represented : Represented parameters generators input)
    (zsValid : proof.zs.WF) (s x r ys yx yr : ZMod L)
    (witness : Witness parameters s x r)
    (honest : HonestData parameters proof s x r ys yx yr
      (challenge transcript proof input state)) :
    (verifyDirect transcript generators proof input state).1 = .ok () ↔
      parameters.Pf ≠ 0 ∧ parameters.Ps ≠ 0 ∧ parameters.Cf ≠ 0 ∧ parameters.Df ≠ 0 ∧
      ys • parameters.Pf ≠ 0 ∧ yx • parameters.G + ys • parameters.Df ≠ 0 ∧
      yx • parameters.G + yr • parameters.H ≠ 0 ∧ yr • parameters.Ps ≠ 0 := by
  obtain ⟨Y0, decode0, rep0⟩ := encoded_point_decode honest.Y0
  obtain ⟨Y1, decode1, rep1⟩ := encoded_point_decode honest.Y1
  obtain ⟨Y2, decode2, rep2⟩ := encoded_point_decode honest.Y2
  obtain ⟨Y3, decode3, rep3⟩ := encoded_point_decode honest.Y3
  have equations : Documented parameters (ys • parameters.Pf)
      (yx • parameters.G + ys • parameters.Df) (yx • parameters.G + yr • parameters.H)
      (yr • parameters.Ps) (challenge transcript proof input state)
      (scalarToField proof.zs) (scalarToField proof.zx) (scalarToField proof.zr) := by
    rw [honest.zs, honest.zx, honest.zr]
    exact algebraic_completeness parameters s x r witness _ ys yx yr
  have residual := documented_folded parameters _ _ _ _
    (challenge transcript proof input state) (weight transcript proof input state)
    (scalarToField proof.zs) (scalarToField proof.zx) (scalarToField proof.zr) equations
  rw [verify_ok_iff_folded transcript generators proof input state parameters represented
    Y0 Y1 Y2 Y3 _ _ _ _ decode0 decode1 decode2 decode3 rep0 rep1 rep2 rep3 zsValid]
  simp only [residual, and_true]
  exact honest_guards_iff proof input parameters ys yx yr represented.Pf represented.Ps
    represented.Cf represented.Df honest.Y0 honest.Y1 honest.Y2 honest.Y3

/-- A nonzero generator and the key witness derive the first public-key guard. -/
theorem first_pubkey_ne_zero (parameters : Parameters) (s : ZMod L)
    (keyEquation : s • parameters.Pf = parameters.H) (nonzeroH : parameters.H ≠ 0) :
    parameters.Pf ≠ 0 := by
  intro zero
  apply nonzeroH
  rw [← keyEquation, zero, smul_zero]

/-- **D with the nonzero generator fact:** the exact remaining conditions are seven checks.
The second commitment and handle are absent, even when both are zero. Nonzero individual
nonces do not replace the two linear-combination conditions. -/
theorem verify_honest_ok_iff_nonzero_generator (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : CiphertextCiphertextEqualityProof)
    (input : Input) (state : transcript.State) (parameters : Parameters)
    (represented : Represented parameters generators input) (zsValid : proof.zs.WF)
    (s x r ys yx yr : ZMod L) (witness : Witness parameters s x r)
    (honest : HonestData parameters proof s x r ys yx yr
      (challenge transcript proof input state)) (nonzeroH : parameters.H ≠ 0) :
    (verifyDirect transcript generators proof input state).1 = .ok () ↔
      parameters.Ps ≠ 0 ∧ parameters.Cf ≠ 0 ∧ parameters.Df ≠ 0 ∧ ys ≠ 0 ∧ yr ≠ 0 ∧
      yx • parameters.G + ys • parameters.Df ≠ 0 ∧
      yx • parameters.G + yr • parameters.H ≠ 0 := by
  rw [verify_honest_ok_iff transcript generators proof input state parameters represented
    zsValid s x r ys yx yr witness honest]
  have nonzeroPf := first_pubkey_ne_zero parameters s witness.1 nonzeroH
  simp only [ne_eq, smul_eq_zero, not_or]
  tauto

/-- A zero secret nonce produces the forbidden first announcement and is rejected.
This result places no conditions on the other announcements, responses or public points. -/
theorem honest_zero_secret_nonce_rejected (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : CiphertextCiphertextEqualityProof)
    (input : Input) (state : transcript.State) (Pf : Edwards.RistrettoGroup) (ys : ZMod L)
    (encoded : EncodedPoint proof.Y0 (ys • Pf)) (zero : ys = 0) :
    (verifyDirect transcript generators proof input state).1 ≠ .ok () := by
  have identity : Sigma.isIdentityEncoding proof.Y0 = true :=
    (sigma_is_identity_encoding_of_encoded encoded).mpr (by rw [zero, zero_smul])
  apply verify_reject_of_guard transcript generators proof input state
  tauto

/-- A zero opening nonce is another honest rejection, independently of every other input. -/
theorem honest_zero_opening_nonce_rejected (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : CiphertextCiphertextEqualityProof)
    (input : Input) (state : transcript.State) (Ps : Edwards.RistrettoGroup) (yr : ZMod L)
    (encoded : EncodedPoint proof.Y3 (yr • Ps)) (zero : yr = 0) :
    (verifyDirect transcript generators proof input state).1 ≠ .ok () := by
  have identity : Sigma.isIdentityEncoding proof.Y3 = true :=
    (sigma_is_identity_encoding_of_encoded encoded).mpr (by rw [zero, zero_smul])
  apply verify_reject_of_guard transcript generators proof input state
  tauto

/-- Cancelling honest terms in the first ciphertext announcement cause actual rejection. -/
theorem honest_first_cancellation_rejected (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : CiphertextCiphertextEqualityProof)
    (input : Input) (state : transcript.State) (G Df : Edwards.RistrettoGroup)
    (ys yx : ZMod L) (encoded : EncodedPoint proof.Y1 (yx • G + ys • Df))
    (cancellation : yx • G + ys • Df = 0) :
    (verifyDirect transcript generators proof input state).1 ≠ .ok () := by
  have identity := (sigma_is_identity_encoding_of_encoded encoded).mpr cancellation
  apply verify_reject_of_guard transcript generators proof input state
  tauto

/-- Cancelling honest terms in the second commitment announcement cause actual rejection. -/
theorem honest_second_cancellation_rejected (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : CiphertextCiphertextEqualityProof)
    (input : Input) (state : transcript.State) (G H : Edwards.RistrettoGroup)
    (yx yr : ZMod L) (encoded : EncodedPoint proof.Y2 (yx • G + yr • H))
    (cancellation : yx • G + yr • H = 0) :
    (verifyDirect transcript generators proof input state).1 ≠ .ok () := by
  have identity := (sigma_is_identity_encoding_of_encoded encoded).mpr cancellation
  apply verify_reject_of_guard transcript generators proof input state
  tauto

/-- All three nonce scalars can be nonzero while the second announcement cancels.
The relation between generators is a mathematical equality, with no independence premise. -/
theorem nonzero_nonces_can_cancel (G H : Edwards.RistrettoGroup) (k : ZMod L)
    (relation : H = k • G) (nonzeroH : H ≠ 0) :
    ∃ ys yx yr : ZMod L, ys ≠ 0 ∧ yx ≠ 0 ∧ yr ≠ 0 ∧ yx • G + yr • H = 0 := by
  have nonzeroK : k ≠ 0 := by
    intro zero
    apply nonzeroH
    rw [relation, zero, zero_smul]
  refine ⟨1, -k, 1, one_ne_zero, neg_ne_zero.mpr nonzeroK, one_ne_zero, ?_⟩
  simp only [neg_smul, one_smul, relation, neg_add_cancel]

end Solanalib.Math.SolanaZkSdk.CiphertextCiphertextEquality
