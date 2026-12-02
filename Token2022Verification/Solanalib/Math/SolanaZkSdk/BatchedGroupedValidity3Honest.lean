import Solanalib.Math.SolanaZkSdk.BatchedGroupedValidity3

/-!
# Honest batched three-handle proofs: exact acceptance and completeness gaps

The witness equations, compressed honest announcements and scalar response formulas
contain no nonce or identity guards. The acceptance equivalence derives the precise
source restrictions from these formulas. In particular, zero opening randomness in
either component and an identity combined ciphertext remain admissible. A zero
announcement nonce or a cancelling commitment announcement is rejected.

The theorem concludes the exact acceptance conditions for honest proof data.
Random-number generation and prover secrecy remain additional verification obligations.
-/

namespace Solanalib.Math.SolanaZkSdk.BatchedGroupedValidity3

open Curve25519Dalek Edwards
open Solanalib.Specs.Curve25519Dalek
open Solanalib.Specs.SolanaZkSdk
open Solanalib.Specs.SolanaZkSdk.BatchedGroupedValidity3

attribute [local irreducible] RistrettoPoint.isIdentity scalarToField

/-- **D:** honest proofs pass exactly under these source restrictions. All nonces and challenges
are unrestricted inputs; the failed conditions are completeness gaps of the unchanged code. -/
theorem honest_verify_iff (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (G H Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (rep : StatementRep statement Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi)
    (zrValid : proof.inner.zr.WF) (zxValid : proof.inner.zx.WF)
    (xlo rlo xhi rhi yr yx : ZMod L)
    (lo : GroupedValidity3.R G H Pf Ps Pt Clo Dflo Dslo Dtlo xlo rlo)
    (hi : GroupedValidity3.R G H Pf Ps Pt Chi Dfhi Dshi Dthi xhi rhi)
    (encoded0 : EncodedPoint proof.inner.Y0 (yr • H + yx • G))
    (encoded1 : EncodedPoint proof.inner.Y1 (yr • Pf))
    (encoded2 : EncodedPoint proof.inner.Y2 (yr • Ps))
    (encoded3 : EncodedPoint proof.inner.Y3 (yr • Pt))
    (responseR : scalarToField proof.inner.zr = observedC transcript proof statement state *
      (rlo + observedT transcript statement state * rhi) + yr)
    (responseX : scalarToField proof.inner.zx = observedC transcript proof statement state *
      (xlo + observedT transcript statement state * xhi) + yx) :
    (verify transcript generators proof statement state).1 = .ok () ↔
      Pf ≠ 0 ∧ Ps ≠ 0 ∧ Clo ≠ 0 ∧ Chi ≠ 0 ∧ yr ≠ 0 ∧ yr • H + yx • G ≠ 0 := by
  have combined := combine_statement_rep statement (batchChallenge transcript statement state).1
    Pf Ps Pt Clo Chi
    Dflo Dfhi Dslo Dshi Dtlo Dthi rep (batch_challenge_wf transcript statement state)
  have witness := batch_witness G H Pf Ps Pt Clo Chi Dflo Dfhi Dslo Dshi Dtlo Dthi
    xlo rlo xhi rhi (observedT transcript statement state) lo hi
  rw [verify_ok_iff, GroupedValidity3.honest_verifyDirect_iff transcript generators proof.inner _ _
    G H Pf Ps Pt _ _ _ _ gRep hRep combined zrValid zxValid _ _ yr yx witness
    encoded0 encoded1 encoded2 encoded3 responseR responseX]
  simp only [Bool.eq_false_iff, ne_eq, ristretto_is_identity_iff rep.Pf,
    ristretto_is_identity_iff rep.Ps, ristretto_is_identity_iff rep.Clo,
    ristretto_is_identity_iff rep.Chi, smul_eq_zero]
  constructor
  · rintro ⟨hf, hs, hlo, hhi, mixed, first, _⟩
    exact ⟨hf, hs, hlo, hhi, (not_or.mp first).1, mixed⟩
  · rintro ⟨hf, hs, hlo, hhi, nonce, mixed⟩
    exact ⟨hf, hs, hlo, hhi, mixed, not_or.mpr ⟨nonce, hf⟩, not_or.mpr ⟨nonce, hs⟩⟩

/-- A zero opening nonce forces an identity first-handle announcement and source rejection.
No validity or nonidentity premise is imposed on any unrelated public or proof input. -/
theorem reject_zero_opening_nonce (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (Pf : RistrettoGroup) (yr : ZMod L)
    (encoded1 : EncodedPoint proof.inner.Y1 (yr • Pf)) (zeroNonce : yr = 0) :
    (verify transcript generators proof statement state).1 ≠ .ok () := by
  apply verify_reject_of_identity_announcement transcript generators proof statement state
  right
  left
  apply (sigma_is_identity_encoding_of_encoded encoded1).mpr
  simp only [zeroNonce, zero_smul]

/-- Cancellation in the mixed honest announcement is an independent rejection case.
Nonzero individual nonce components do not remove this source guard. -/
theorem reject_cancelled_announcement (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : Proof) (statement : Statement)
    (state : transcript.State) (G H : RistrettoGroup) (yr yx : ZMod L)
    (encoded0 : EncodedPoint proof.inner.Y0 (yr • H + yx • G))
    (cancellation : yr • H + yx • G = 0) :
    (verify transcript generators proof statement state).1 ≠ .ok () := by
  apply verify_reject_of_identity_announcement transcript generators proof statement state
  left
  exact (sigma_is_identity_encoding_of_encoded encoded0).mpr cancellation

/-- Two nonzero nonce components can still cancel when the two generators are related.
The relation is a mathematical witness, not an assumption of generator independence. -/
theorem nonzero_nonces_cancel (G H : RistrettoGroup) (h : ZMod L)
    (relation : H = h • G) (hNonzero : h ≠ 0) :
    (1 : ZMod L) ≠ 0 ∧ -h ≠ 0 ∧ (1 : ZMod L) • H + (-h) • G = 0 := by
  refine ⟨one_ne_zero, neg_ne_zero.mpr hNonzero, ?_⟩
  rw [relation]
  module

/-- The source rejects this cancelling announcement with both nonce components nonzero. -/
theorem reject_with_nonzero_nonces (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : Proof) (statement : Statement)
    (state : transcript.State) (G H : RistrettoGroup) (h : ZMod L)
    (relation : H = h • G) (hNonzero : h ≠ 0)
    (encoded0 : EncodedPoint proof.inner.Y0 ((1 : ZMod L) • H + (-h) • G)) :
    (1 : ZMod L) ≠ 0 ∧ -h ≠ 0 ∧
      (verify transcript generators proof statement state).1 ≠ .ok () := by
  obtain ⟨oneNonzero, negNonzero, cancellation⟩ := nonzero_nonces_cancel G H h relation hNonzero
  exact ⟨oneNonzero, negNonzero,
    reject_cancelled_announcement transcript generators proof statement state G H 1 (-h)
      encoded0 cancellation⟩

/-- Both original commitments may be nonzero while the complete combined instance is zero.
This admissible case occurs with zero component openings at batching challenge `-1`. -/
theorem combined_zero_witness (G H Pf Ps Pt : RistrettoGroup) :
    GroupedValidity3.R G H Pf Ps Pt G 0 0 0 1 0 ∧
      GroupedValidity3.R G H Pf Ps Pt
        (G + (-1 : ZMod L) • G) (0 + (-1 : ZMod L) • (0 : RistrettoGroup))
        (0 + (-1 : ZMod L) • (0 : RistrettoGroup))
        (0 + (-1 : ZMod L) • (0 : RistrettoGroup)) 0 0 ∧
      G + (-1 : ZMod L) • G = 0 := by
  simp [GroupedValidity3.R]

/-- An actual accepting execution can have an identity combined commitment and zero combined
handles. Both original commitments remain nonzero, as the unchanged wrapper requires. -/
theorem accepts_with_identity_combination (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : Proof) (statement : Statement)
    (state : transcript.State) (G H : RistrettoGroup)
    (gRep : RistrettoRep generators.G G) (hRep : RistrettoRep generators.H H)
    (rep : StatementRep statement H H 0 G G 0 0 0 0 0 0)
    (zrValid : proof.inner.zr.WF) (zxValid : proof.inner.zx.WF)
    (gNonzero : G ≠ 0) (hNonzero : H ≠ 0)
    (batching : observedT transcript statement state = -1)
    (encoded0 : EncodedPoint proof.inner.Y0 H)
    (encoded1 : EncodedPoint proof.inner.Y1 H)
    (encoded2 : EncodedPoint proof.inner.Y2 H)
    (encoded3 : EncodedPoint proof.inner.Y3 0)
    (responseR : scalarToField proof.inner.zr = 1)
    (responseX : scalarToField proof.inner.zx = 0) :
    (verify transcript generators proof statement state).1 = .ok () ∧
      (combine statement (batchChallenge transcript statement state).1).C.isIdentity = true := by
  have witness : GroupedValidity3.R G H H H 0 G 0 0 0 1 0 := by
    simp [GroupedValidity3.R]
  have honest0 : EncodedPoint proof.inner.Y0 ((1 : ZMod L) • H + (0 : ZMod L) • G) := by
    simpa only [one_smul, zero_smul, add_zero] using encoded0
  have honest1 : EncodedPoint proof.inner.Y1 ((1 : ZMod L) • H) := by
    simpa only [one_smul] using encoded1
  have honest2 : EncodedPoint proof.inner.Y2 ((1 : ZMod L) • H) := by
    simpa only [one_smul] using encoded2
  have honest3 : EncodedPoint proof.inner.Y3 ((1 : ZMod L) • (0 : RistrettoGroup)) := by
    simpa only [smul_zero] using encoded3
  have honestR : scalarToField proof.inner.zr = observedC transcript proof statement state *
      (0 + observedT transcript statement state * 0) + 1 := by
    simpa only [mul_zero, zero_add] using responseR
  have honestX : scalarToField proof.inner.zx = observedC transcript proof statement state *
      (1 + observedT transcript statement state * 1) + 0 := by
    simpa only [batching, mul_one, add_neg_cancel, mul_zero, add_zero] using responseX
  constructor
  · apply (honest_verify_iff transcript generators proof statement state
      G H H H 0 G G 0 0 0 0 0 0 gRep hRep rep zrValid zxValid 1 0 1 0 1 0
      witness witness honest0 honest1 honest2 honest3 honestR honestX).mpr
    exact ⟨hNonzero, hNonzero, gNonzero, gNonzero, one_ne_zero,
      by simpa only [one_smul, zero_smul, add_zero] using hNonzero⟩
  · have combined := combine_statement_rep statement _ H H 0 G G 0 0 0 0 0 0 rep
      (batch_challenge_wf transcript statement state)
    apply (ristretto_is_identity_iff combined.commitment).mpr
    change G + observedT transcript statement state • G = 0
    simp only [batching, neg_smul, one_smul, add_neg_cancel]

end Solanalib.Math.SolanaZkSdk.BatchedGroupedValidity3
