import Solanalib.Math.SolanaZkSdk.BatchedGroupedValidity2

/-!
# Honest-data classification for the direct batched two-handle verifier

The acceptance classification concludes the exact nonidentity conditions on the first
key, both component commitments and two announcements.
Honest announcement formulas include every nonce.
Their decoding and identity-byte meaning follow from the proved direct Ristretto
compressor and decoder.
The response formulas use the total honest transcript prefix; an execution rejected
by an earlier guard need not reach any of the corresponding verifier challenges.
-/

namespace Solanalib.Math.SolanaZkSdk.BatchedGroupedValidity2

open Curve25519Dalek Edwards
open Solanalib.Specs.Curve25519Dalek
open Solanalib.Specs.SolanaZkSdk
open Solanalib.Specs.SolanaZkSdk.BatchedGroupedValidity2

attribute [local irreducible] scalarToField RistrettoPoint.isIdentity

/-- Honest encodings always decode, including the identity allowed for the second handle. -/
theorem decoded_of_encoded (proof : Proof) (Y0 Y1 Y2 : RistrettoGroup)
    (encoded0 : EncodedPoint proof.inner.Y0 Y0)
    (encoded1 : EncodedPoint proof.inner.Y1 Y1)
    (encoded2 : EncodedPoint proof.inner.Y2 Y2) :
    GroupedValidity2.Decoded proof.inner Y0 Y1 Y2 := by
  obtain ⟨raw0, d0, rep0⟩ := encoded_point_decode encoded0
  obtain ⟨raw1, d1, rep1⟩ := encoded_point_decode encoded1
  obtain ⟨raw2, d2, rep2⟩ := encoded_point_decode encoded2
  exact ⟨raw0, raw1, raw2, d0, d1, d2, rep0, rep1, rep2⟩

/-- Source compression discharges decoding and identifies the two announcement byte guards. -/
theorem verify_ok_iff_encoded (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (G H Pf Ps Clo Chi Dflo Dfhi Dslo Dshi Y0 Y1 Y2 : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (rep : StatementRep statement Pf Ps Clo Chi Dflo Dfhi Dslo Dshi)
    (zrValid : proof.inner.zr.WF) (zxValid : proof.inner.zx.WF)
    (encoded0 : EncodedPoint proof.inner.Y0 Y0)
    (encoded1 : EncodedPoint proof.inner.Y1 Y1)
    (encoded2 : EncodedPoint proof.inner.Y2 Y2) :
    (verify transcript generators proof statement state).1 = .ok () ↔
      Pf ≠ 0 ∧ Clo ≠ 0 ∧ Chi ≠ 0 ∧ Y0 ≠ 0 ∧ Y1 ≠ 0 ∧
      foldedResidual G H Pf Ps Clo Chi Dflo Dfhi Dslo Dshi Y0 Y1 Y2
        (observedT transcript statement state) (observedC transcript proof statement state)
        (observedW transcript proof statement state)
        (scalarToField proof.inner.zr) (scalarToField proof.inner.zx) = 0 := by
  rw [verify_ok_iff_folded transcript generators proof statement state G H Pf Ps Clo Chi
    Dflo Dfhi Dslo Dshi Y0 Y1 Y2 gRep hRep rep zrValid zxValid
    (decoded_of_encoded proof Y0 Y1 Y2 encoded0 encoded1 encoded2)]
  rw [sigma_is_identity_encoding_false_of_encoded encoded0,
    sigma_is_identity_encoding_false_of_encoded encoded1]

/-- **D:** exact acceptance of unrestricted honest formulas. This equivalence exposes
the zero-nonce and cancellation exclusions instead of treating them as honesty premises.
Neither a nonzero combined commitment nor a nonzero batching challenge is required. -/
theorem honest_verify_iff (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (G H Pf Ps Clo Chi Dflo Dfhi Dslo Dshi : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (rep : StatementRep statement Pf Ps Clo Chi Dflo Dfhi Dslo Dshi)
    (zrValid : proof.inner.zr.WF) (zxValid : proof.inner.zx.WF)
    (xlo rlo xhi rhi yr yx : ZMod L)
    (low : GroupedValidity2.R G H Pf Ps Clo Dflo Dslo xlo rlo)
    (high : GroupedValidity2.R G H Pf Ps Chi Dfhi Dshi xhi rhi)
    (announcement0 : EncodedPoint proof.inner.Y0 (yr • H + yx • G))
    (announcement1 : EncodedPoint proof.inner.Y1 (yr • Pf))
    (announcement2 : EncodedPoint proof.inner.Y2 (yr • Ps))
    (responseR : scalarToField proof.inner.zr = observedC transcript proof statement state *
      (rlo + observedT transcript statement state * rhi) + yr)
    (responseX : scalarToField proof.inner.zx = observedC transcript proof statement state *
      (xlo + observedT transcript statement state * xhi) + yx) :
    (verify transcript generators proof statement state).1 = .ok () ↔
      Pf ≠ 0 ∧ Clo ≠ 0 ∧ Chi ≠ 0 ∧ yr ≠ 0 ∧ yr • H + yx • G ≠ 0 := by
  have honest := completeness G H Pf Ps Clo Chi Dflo Dfhi Dslo Dshi xlo rlo xhi rhi
    (observedT transcript statement state) (observedC transcript proof statement state)
    yr yx low high
  have folded : foldedResidual G H Pf Ps Clo Chi Dflo Dfhi Dslo Dshi
      (yr • H + yx • G) (yr • Pf) (yr • Ps)
      (observedT transcript statement state) (observedC transcript proof statement state)
      (observedW transcript proof statement state)
      (scalarToField proof.inner.zr) (scalarToField proof.inner.zx) = 0 := by
    rw [responseR, responseX]
    exact GroupedValidity2.accepts_imp_folded G H Pf Ps _ _ _ _ _ _
      (observedC transcript proof statement state) (observedW transcript proof statement state)
      _ _ honest
  rw [verify_ok_iff_encoded transcript generators proof statement state G H Pf Ps Clo Chi
    Dflo Dfhi Dslo Dshi (yr • H + yx • G) (yr • Pf) (yr • Ps)
    gRep hRep rep zrValid zxValid announcement0 announcement1 announcement2]
  rw [folded]
  simp only [and_true, smul_ne_zero_iff]
  constructor
  · rintro ⟨firstKey, lowCommitment, highCommitment, announcement, nonce, _⟩
    exact ⟨firstKey, lowCommitment, highCommitment, nonce, announcement⟩
  · rintro ⟨firstKey, lowCommitment, highCommitment, nonce, announcement⟩
    exact ⟨firstKey, lowCommitment, highCommitment, announcement, nonce, firstKey⟩

/-- An honest zero opening nonce always rejects, regardless of every other proof field.
There are deliberately no unrelated witness or representation hypotheses in this result. -/
theorem reject_zero_opening_nonce (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (Pf : RistrettoGroup) (honest : EncodedPoint proof.inner.Y1 ((0 : ZMod L) • Pf)) :
    (verify transcript generators proof statement state).1 ≠ .ok () := by
  apply Solanalib.Specs.SolanaZkSdk.BatchedGroupedValidity2.verify_reject_announcement
    transcript generators proof statement state
  right
  exact (sigma_is_identity_encoding_of_encoded honest).mpr (zero_smul _ _)

/-- Honest cancellation of the commitment announcement rejects even when the nonces
individually satisfy a proposed nonzero restriction. The cancellation equality is the real test. -/
theorem reject_cancelled_announcement (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : Proof) (statement : Statement)
    (state : transcript.State) (G H : RistrettoGroup) (yr yx : ZMod L)
    (honest : EncodedPoint proof.inner.Y0 (yr • H + yx • G))
    (cancelled : yr • H + yx • G = 0) :
    (verify transcript generators proof statement state).1 ≠ .ok () := by
  apply Solanalib.Specs.SolanaZkSdk.BatchedGroupedValidity2.verify_reject_announcement
    transcript generators proof statement state
  left
  exact (sigma_is_identity_encoding_of_encoded honest).mpr cancelled

/-- Both nonce scalars can be nonzero while the commitment announcement cancels.
The parameter `k` expresses a possible relation between the two Pedersen bases. -/
theorem nonzero_nonce_cancellation (G : RistrettoGroup) (k : ZMod L) (nonzero : k ≠ 0) :
    (1 : ZMod L) ≠ 0 ∧ -k ≠ 0 ∧ (1 : ZMod L) • (k • G) + (-k) • G = 0 := by
  refine ⟨one_ne_zero, neg_ne_zero.mpr nonzero, ?_⟩
  simp only [one_smul, neg_smul, add_neg_cancel]

/-- Honest nonzero component commitments may cancel completely and still be accepted.
This family also permits the optional key, both openings, every handle and the value nonce
to be zero. The positive result uses the actual combined-point identity test. -/
theorem accepts_with_identity_combination (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : Proof) (statement : Statement)
    (state : transcript.State) (G H : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (rep : StatementRep statement H 0 G G 0 0 0 0)
    (zrValid : proof.inner.zr.WF) (zxValid : proof.inner.zx.WF)
    (gNonzero : G ≠ 0) (hNonzero : H ≠ 0)
    (batching : observedT transcript statement state = -1)
    (encoded0 : EncodedPoint proof.inner.Y0 H)
    (encoded1 : EncodedPoint proof.inner.Y1 H)
    (encoded2 : EncodedPoint proof.inner.Y2 0)
    (responseR : scalarToField proof.inner.zr = 1)
    (responseX : scalarToField proof.inner.zx = 0) :
    (verify transcript generators proof statement state).1 = .ok () ∧
      (combine statement (batchChallenge transcript statement state).1).C.isIdentity = true := by
  have witness : GroupedValidity2.R G H H 0 G 0 0 1 0 := by
    simp only [GroupedValidity2.R, one_smul, zero_smul, add_zero, true_and]
  have honest0 : EncodedPoint proof.inner.Y0 ((1 : ZMod L) • H + (0 : ZMod L) • G) := by
    simpa only [one_smul, zero_smul, add_zero] using encoded0
  have honest1 : EncodedPoint proof.inner.Y1 ((1 : ZMod L) • H) := by
    simpa only [one_smul] using encoded1
  have honest2 : EncodedPoint proof.inner.Y2 ((1 : ZMod L) • (0 : RistrettoGroup)) := by
    simpa only [smul_zero] using encoded2
  have honestR : scalarToField proof.inner.zr = observedC transcript proof statement state *
      (0 + observedT transcript statement state * 0) + 1 := by
    simpa only [mul_zero, zero_add] using responseR
  have honestX : scalarToField proof.inner.zx = observedC transcript proof statement state *
      (1 + observedT transcript statement state * 1) + 0 := by
    simpa only [batching, mul_one, add_neg_cancel, mul_zero, add_zero] using responseX
  constructor
  · apply (honest_verify_iff transcript generators proof statement state
      G H H 0 G G 0 0 0 0 gRep hRep rep zrValid zxValid 1 0 1 0 1 0
      witness witness honest0 honest1 honest2 honestR honestX).mpr
    exact ⟨hNonzero, gNonzero, gNonzero, one_ne_zero,
      by simpa only [one_smul, zero_smul, add_zero] using hNonzero⟩
  · have combined := combine_rep statement _ H 0 G G 0 0 0 0 rep
      (batch_challenge_wf transcript statement state)
    apply (ristretto_is_identity_iff combined.commitment).mpr
    change G + observedT transcript statement state • G = 0
    simp only [batching, neg_smul, one_smul, add_neg_cancel]

end Solanalib.Math.SolanaZkSdk.BatchedGroupedValidity2
