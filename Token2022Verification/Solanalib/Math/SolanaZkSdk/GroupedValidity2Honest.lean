import Solanalib.Math.SolanaZkSdk.GroupedValidity2

/-!
# Exact acceptance of honest grouped-validity data with two handles

Honest compression is related to the actual decoder by the direct Dalek roundtrip.
Neither the encoding relation nor the honest response equations include a verifier
guard. The results quantify over every pair of nonces, and identify rejection of
zero opening nonces and cancelling commitment announcements as completeness gaps.
-/

namespace Solanalib.Math.SolanaZkSdk.GroupedValidity2

open Curve25519Dalek Curve25519Dalek.Edwards
open Solanalib.Specs.SolanaZkSdk
open Solanalib.Specs.SolanaZkSdk.GroupedValidity2
open Solanalib.Specs.Curve25519Dalek

attribute [local irreducible] Scalar.mul Scalar.neg scalarToField

/-- All honestly compressed announcements decode, including encodings of the identity. -/
theorem decoded_of_encoded (proof : Proof) (Y0 Y1 Y2 : RistrettoGroup)
    (encoded0 : EncodedPoint proof.Y0 Y0) (encoded1 : EncodedPoint proof.Y1 Y1)
    (encoded2 : EncodedPoint proof.Y2 Y2) : Decoded proof Y0 Y1 Y2 := by
  obtain ⟨raw0, d0, r0⟩ := encoded_point_decode encoded0
  obtain ⟨raw1, d1, r1⟩ := encoded_point_decode encoded1
  obtain ⟨raw2, d2, r2⟩ := encoded_point_decode encoded2
  exact ⟨raw0, raw1, raw2, d0, d1, d2, r0, r1, r2⟩

/-- Direct acceptance of genuine encodings is exactly two nonidentity announcements
and the source folded equation. No public-point guard belongs to this statement. -/
theorem verifyDirect_ok_iff_encoded (T : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : T.State)
    (G H Pf Ps C Df Ds Y0 Y1 Y2 : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (statementRep : StatementRep statement Pf Ps C Df Ds)
    (zrValid : proof.zr.WF) (zxValid : proof.zx.WF)
    (encoded0 : EncodedPoint proof.Y0 Y0) (encoded1 : EncodedPoint proof.Y1 Y1)
    (encoded2 : EncodedPoint proof.Y2 Y2) :
    (verifyDirect T generators proof statement state).1 = .ok () ↔
      Y0 ≠ 0 ∧ Y1 ≠ 0 ∧ foldedResidual G H Pf Ps C Df Ds Y0 Y1 Y2
        (observedC T proof state) (observedW T proof state)
        (scalarToField proof.zr) (scalarToField proof.zx) = 0 := by
  rw [verifyDirect_ok_iff_folded T generators proof statement state
    G H Pf Ps C Df Ds Y0 Y1 Y2 gRep hRep statementRep zrValid zxValid
    (decoded_of_encoded proof Y0 Y1 Y2 encoded0 encoded1 encoded2)]
  rw [sigma_is_identity_encoding_false_of_encoded encoded0,
    sigma_is_identity_encoding_false_of_encoded encoded1]

/-- Public acceptance of genuine encodings adds exactly the first-key and commitment guards. -/
theorem verify_ok_iff_encoded (T : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : T.State)
    (G H Pf Ps C Df Ds Y0 Y1 Y2 : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (statementRep : StatementRep statement Pf Ps C Df Ds)
    (zrValid : proof.zr.WF) (zxValid : proof.zx.WF)
    (encoded0 : EncodedPoint proof.Y0 Y0) (encoded1 : EncodedPoint proof.Y1 Y1)
    (encoded2 : EncodedPoint proof.Y2 Y2) :
    (verify T generators proof statement state).1 = .ok () ↔
      Pf ≠ 0 ∧ C ≠ 0 ∧ Y0 ≠ 0 ∧ Y1 ≠ 0 ∧
      foldedResidual G H Pf Ps C Df Ds Y0 Y1 Y2
        (observedC T proof (hashContext T statement state))
        (observedW T proof (hashContext T statement state))
        (scalarToField proof.zr) (scalarToField proof.zx) = 0 := by
  rw [verify_ok_iff_folded T generators proof statement state
    G H Pf Ps C Df Ds Y0 Y1 Y2 gRep hRep statementRep zrValid zxValid
    (decoded_of_encoded proof Y0 Y1 Y2 encoded0 encoded1 encoded2)]
  rw [sigma_is_identity_encoding_false_of_encoded encoded0,
    sigma_is_identity_encoding_false_of_encoded encoded1]

/-- **D, internal verifier:** the honest equations always hold; the direct verifier
accepts exactly when its two honest announcement expressions are nonzero. -/
theorem honest_verifyDirect_iff (T : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : T.State)
    (G H Pf Ps C Df Ds : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (statementRep : StatementRep statement Pf Ps C Df Ds)
    (zrValid : proof.zr.WF) (zxValid : proof.zx.WF) (x r yr yx : ZMod L)
    (witness : R G H Pf Ps C Df Ds x r)
    (encoded0 : EncodedPoint proof.Y0 (yr • H + yx • G))
    (encoded1 : EncodedPoint proof.Y1 (yr • Pf))
    (encoded2 : EncodedPoint proof.Y2 (yr • Ps))
    (responseR : scalarToField proof.zr = observedC T proof state * r + yr)
    (responseX : scalarToField proof.zx = observedC T proof state * x + yx) :
    (verifyDirect T generators proof statement state).1 = .ok () ↔
      yr • H + yx • G ≠ 0 ∧ yr • Pf ≠ 0 := by
  rw [verifyDirect_ok_iff_encoded T generators proof statement state
    G H Pf Ps C Df Ds (yr • H + yx • G) (yr • Pf) (yr • Ps)
    gRep hRep statementRep zrValid zxValid encoded0 encoded1 encoded2]
  have documented := completeness G H Pf Ps C Df Ds x r witness (observedC T proof state) yr yx
  rw [← responseR, ← responseX] at documented
  rw [accepts_imp_folded G H Pf Ps C Df Ds _ _ _ _ _ _ _ documented]
  simp only [and_true]

/-- **D:** exact public acceptance for honest data at every nonce pair. The zero opening
nonce and cancellation exclusions are derived conclusions, not premises defining honesty. -/
theorem honest_verify_iff (T : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : T.State)
    (G H Pf Ps C Df Ds : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (statementRep : StatementRep statement Pf Ps C Df Ds)
    (zrValid : proof.zr.WF) (zxValid : proof.zx.WF) (x r yr yx : ZMod L)
    (witness : R G H Pf Ps C Df Ds x r)
    (encoded0 : EncodedPoint proof.Y0 (yr • H + yx • G))
    (encoded1 : EncodedPoint proof.Y1 (yr • Pf))
    (encoded2 : EncodedPoint proof.Y2 (yr • Ps))
    (responseR : scalarToField proof.zr =
      observedC T proof (hashContext T statement state) * r + yr)
    (responseX : scalarToField proof.zx =
      observedC T proof (hashContext T statement state) * x + yx) :
    (verify T generators proof statement state).1 = .ok () ↔
      Pf ≠ 0 ∧ C ≠ 0 ∧ yr ≠ 0 ∧ yr • H + yx • G ≠ 0 := by
  rw [verify_ok_iff, honest_verifyDirect_iff T generators proof statement _
    G H Pf Ps C Df Ds gRep hRep statementRep zrValid zxValid x r yr yx witness
    encoded0 encoded1 encoded2 responseR responseX]
  simp only [Bool.eq_false_iff, ne_eq, ristretto_is_identity_iff statementRep.pf,
    ristretto_is_identity_iff statementRep.commitment, smul_eq_zero]
  tauto

/-- **D, zero-nonce gap:** an honestly encoded zero opening nonce is rejected by the
direct verifier, regardless of the opening, response, other announcements or public data. -/
theorem honest_zero_nonce_direct_rejects (T : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : T.State) (Pf : RistrettoGroup)
    (encoded : EncodedPoint proof.Y1 ((0 : ZMod L) • Pf)) :
    (verifyDirect T generators proof statement state).1 ≠ .ok () := by
  apply verifyDirect_reject_announcement T generators proof statement state
  exact Or.inr ((sigma_is_identity_encoding_of_encoded encoded).mpr (zero_smul _ _))

/-- The public wrapper also rejects that honest zero nonce, with no guard premise. -/
theorem honest_zero_nonce_rejects (T : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : T.State) (Pf : RistrettoGroup)
    (encoded : EncodedPoint proof.Y1 ((0 : ZMod L) • Pf)) :
    (verify T generators proof statement state).1 ≠ .ok () := by
  apply verify_reject_announcement T generators proof statement state
  exact Or.inr ((sigma_is_identity_encoding_of_encoded encoded).mpr (zero_smul _ _))

/-- **D, cancellation gap:** the sum of two nonzero nonce contributions may still be
the identity. The source rejects the cancelling sum rather than testing either nonce. -/
theorem honest_cancellation_rejects (T : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : T.State)
    (G H : RistrettoGroup) (yr yx : ZMod L)
    (encoded : EncodedPoint proof.Y0 (yr • H + yx • G))
    (cancels : yr • H + yx • G = 0) :
    (verify T generators proof statement state).1 ≠ .ok () := by
  apply verify_reject_announcement T generators proof statement state
  exact Or.inl ((sigma_is_identity_encoding_of_encoded encoded).mpr cancels)

end Solanalib.Math.SolanaZkSdk.GroupedValidity2
