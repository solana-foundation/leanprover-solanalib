import Solanalib.Math.SolanaZkSdk.PercentageWithCapDirect

/-!
# Exact honest acceptance for the direct percentage verifier

The encoding relation means compression by the actual Dalek implementation. Its roundtrip
theorem supplies successful decoding, including for identity points. Honest data contain no
nonidentity guard, so the equivalences below expose all genuine completeness exclusions.

Both branch results concern the witness, announcement and response formulas. They do not
claim to implement random sampling, zeroization or the numeric branch-selection policy of
the full source prover. The max sub-challenge canonicality is a source representation fact,
separate from the semantic conditions in the conclusions.
-/

namespace Solanalib.Math.SolanaZkSdk.PercentageWithCap

open Curve25519Dalek
open Solanalib.Specs.SolanaZkSdk
open Solanalib.Specs.Curve25519Dalek
open PercentageWithCapProof

/-- Actual public identity tests and actual compressed-byte guards correspond exactly to
the six group conditions. Encoding and point representation permit zero throughout. -/
theorem rawGuards_iff_group_guards (proof : PercentageWithCapProof)
    (C_max C_delta C_claimed : RistrettoPoint) (cm cd cc ym yd yc : Edwards.RistrettoGroup)
    (hCm : RistrettoRep C_max cm) (hCd : RistrettoRep C_delta cd)
    (hCc : RistrettoRep C_claimed cc)
    (hYm : EncodedPoint proof.percentage_max_proof.Y_max_proof ym)
    (hYd : EncodedPoint proof.percentage_equality_proof.Y_delta yd)
    (hYc : EncodedPoint proof.percentage_equality_proof.Y_claimed yc) :
    RawGuards proof C_max C_delta C_claimed ↔ guards cm cd cc ym yd yc := by
  simp only [RawGuards, guards, Bool.eq_false_iff, ne_eq,
    ristretto_is_identity_iff hCm, ristretto_is_identity_iff hCd, ristretto_is_identity_iff hCc,
    sigma_is_identity_encoding_of_encoded hYm, sigma_is_identity_encoding_of_encoded hYd,
    sigma_is_identity_encoding_of_encoded hYc]

/-- Valid source encodings discharge decoding without any source guard assumptions.
This is the direct success characterization for arbitrary represented proof data. -/
theorem verify_direct_ok_iff_guardedFold (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : PercentageWithCapProof)
    (C_max C_delta C_claimed : RistrettoPoint) (max_value : UInt64)
    (g h cm cd cc ym yd yc : Edwards.RistrettoGroup) (state : transcript.State)
    (hG : RistrettoRep generators.G g) (hH : RistrettoRep generators.H h)
    (hCm : RistrettoRep C_max cm) (hCd : RistrettoRep C_delta cd)
    (hCc : RistrettoRep C_claimed cc)
    (hYm : EncodedPoint proof.percentage_max_proof.Y_max_proof ym)
    (hYd : EncodedPoint proof.percentage_equality_proof.Y_delta yd)
    (hYc : EncodedPoint proof.percentage_equality_proof.Y_claimed yc)
    (hcmax : proof.percentage_max_proof.c_max_proof.WF) :
    (verifyDirect transcript generators proof C_max C_delta C_claimed max_value state).1 =
        .ok () ↔
      guardedFold g h cm cd cc (max_value.toNat : ZMod L) ym yd yc
        (directChallenge transcript proof C_max C_delta C_claimed max_value state)
        (scalarToField proof.percentage_max_proof.c_max_proof)
        (scalarToField proof.percentage_max_proof.z_max_proof)
        (scalarToField proof.percentage_equality_proof.z_x)
        (scalarToField proof.percentage_equality_proof.z_delta)
        (scalarToField proof.percentage_equality_proof.z_claimed)
        (directWeight transcript proof C_max C_delta C_claimed max_value state) := by
  obtain ⟨Y_max, hm, repYm⟩ := encoded_point_decode hYm
  obtain ⟨Y_delta, hd, repYd⟩ := encoded_point_decode hYd
  obtain ⟨Y_claimed, hc, repYc⟩ := encoded_point_decode hYc
  have decoded := (decodeAnnouncements_eq_some_iff proof Y_max Y_delta Y_claimed).mpr
    ⟨hm, hd, hc⟩
  have guardCorrespondence := rawGuards_iff_group_guards proof C_max C_delta C_claimed
    cm cd cc ym yd yc hCm hCd hCc hYm hYd hYc
  constructor
  · intro accepted
    have sourceGuards := ((verifyDirect_ok_iff transcript generators proof C_max C_delta
      C_claimed max_value state).mp accepted).1
    refine ⟨guardCorrespondence.mp sourceGuards, ?_⟩
    exact (verify_direct_ok_iff_folded transcript generators proof C_max C_delta C_claimed
      Y_max Y_delta Y_claimed max_value g h cm cd cc ym yd yc state hG hH hCm hCd hCc
      repYm repYd repYc hcmax sourceGuards decoded).mp accepted
  · rintro ⟨groupGuards, fold⟩
    exact (verify_direct_ok_iff_folded transcript generators proof C_max C_delta C_claimed
      Y_max Y_delta Y_claimed max_value g h cm cd cc ym yd yc state hG hH hCm hCd hCc
      repYm repYd repYc hcmax (guardCorrespondence.mpr groupGuards) decoded).mpr fold

/-- **B:** represented documented equations and exactly the implemented six guards imply
success. There is no nonce, nonzero-challenge or nonzero-response restriction. -/
theorem verify_direct_pointB (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : PercentageWithCapProof)
    (C_max C_delta C_claimed : RistrettoPoint) (max_value : UInt64)
    (g h cm cd cc ym yd yc : Edwards.RistrettoGroup) (state : transcript.State)
    (hG : RistrettoRep generators.G g) (hH : RistrettoRep generators.H h)
    (hCm : RistrettoRep C_max cm) (hCd : RistrettoRep C_delta cd)
    (hCc : RistrettoRep C_claimed cc)
    (hYm : EncodedPoint proof.percentage_max_proof.Y_max_proof ym)
    (hYd : EncodedPoint proof.percentage_equality_proof.Y_delta yd)
    (hYc : EncodedPoint proof.percentage_equality_proof.Y_claimed yc)
    (hcmax : proof.percentage_max_proof.c_max_proof.WF)
    (sourceGuards : guards cm cd cc ym yd yc)
    (equations : accepts g h cm cd cc (max_value.toNat : ZMod L) ym yd yc
      (directChallenge transcript proof C_max C_delta C_claimed max_value state)
      (scalarToField proof.percentage_max_proof.c_max_proof)
      (scalarToField proof.percentage_max_proof.z_max_proof)
      (scalarToField proof.percentage_equality_proof.z_x)
      (scalarToField proof.percentage_equality_proof.z_delta)
      (scalarToField proof.percentage_equality_proof.z_claimed)) :
    (verifyDirect transcript generators proof C_max C_delta C_claimed max_value state).1 =
      .ok () := by
  apply (verify_direct_ok_iff_guardedFold transcript generators proof C_max C_delta C_claimed
    max_value g h cm cd cc ym yd yc state hG hH hCm hCd hCc hYm hYd hYc hcmax).mpr
  exact ⟨sourceGuards, folded_of_accepts g h equations _⟩

/-- **D, union:** either honest branch always satisfies the algebraic equations, and actual
success occurs exactly when the six represented points are nonzero. Honesty has no guards. -/
theorem verify_direct_honest_iff (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : PercentageWithCapProof)
    (C_max C_delta C_claimed : RistrettoPoint) (max_value : UInt64)
    (g h cm cd cc ym yd yc : Edwards.RistrettoGroup) (state : transcript.State)
    (hG : RistrettoRep generators.G g) (hH : RistrettoRep generators.H h)
    (hCm : RistrettoRep C_max cm) (hCd : RistrettoRep C_delta cd)
    (hCc : RistrettoRep C_claimed cc)
    (hYm : EncodedPoint proof.percentage_max_proof.Y_max_proof ym)
    (hYd : EncodedPoint proof.percentage_equality_proof.Y_delta yd)
    (hYc : EncodedPoint proof.percentage_equality_proof.Y_claimed yc)
    (hcmax : proof.percentage_max_proof.c_max_proof.WF)
    (honest : Honest g h cm cd cc (max_value.toNat : ZMod L) ym yd yc
      (directChallenge transcript proof C_max C_delta C_claimed max_value state)
      (scalarToField proof.percentage_max_proof.c_max_proof)
      (scalarToField proof.percentage_max_proof.z_max_proof)
      (scalarToField proof.percentage_equality_proof.z_x)
      (scalarToField proof.percentage_equality_proof.z_delta)
      (scalarToField proof.percentage_equality_proof.z_claimed)) :
    (verifyDirect transcript generators proof C_max C_delta C_claimed max_value state).1 =
        .ok () ↔ guards cm cd cc ym yd yc := by
  rw [verify_direct_ok_iff_guardedFold transcript generators proof C_max C_delta C_claimed
    max_value g h cm cd cc ym yd yc state hG hH hCm hCd hCc hYm hYd hYc hcmax]
  exact honest_guardedFold_iff g h honest _

/-- **D, max branch:** all nonces and simulated equality scalars are admitted. The precise
nonzero point expressions appear in the conclusion, rather than as retained guard premises. -/
theorem verify_direct_honest_max_iff (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : PercentageWithCapProof)
    (C_max C_delta C_claimed : RistrettoPoint) (max_value : UInt64)
    (g h cm cd cc : Edwards.RistrettoGroup) (state : transcript.State)
    (rp ceq ymax : ZMod L)
    (hG : RistrettoRep generators.G g) (hH : RistrettoRep generators.H h)
    (hCm : RistrettoRep C_max cm) (hCd : RistrettoRep C_delta cd)
    (hCc : RistrettoRep C_claimed cc)
    (witness : cm = (max_value.toNat : ZMod L) • g + rp • h)
    (hYm : EncodedPoint proof.percentage_max_proof.Y_max_proof (ymax • h))
    (hYd : EncodedPoint proof.percentage_equality_proof.Y_delta
      (scalarToField proof.percentage_equality_proof.z_x • g +
        scalarToField proof.percentage_equality_proof.z_delta • h - ceq • cd))
    (hYc : EncodedPoint proof.percentage_equality_proof.Y_claimed
      (scalarToField proof.percentage_equality_proof.z_x • g +
        scalarToField proof.percentage_equality_proof.z_claimed • h - ceq • cc))
    (hcmax : proof.percentage_max_proof.c_max_proof.WF)
    (subchallenge : scalarToField proof.percentage_max_proof.c_max_proof =
      directChallenge transcript proof C_max C_delta C_claimed max_value state - ceq)
    (response : scalarToField proof.percentage_max_proof.z_max_proof =
      ymax + scalarToField proof.percentage_max_proof.c_max_proof * rp) :
    (verifyDirect transcript generators proof C_max C_delta C_claimed max_value state).1 =
        .ok () ↔
      cm ≠ 0 ∧ cd ≠ 0 ∧ cc ≠ 0 ∧ ymax • h ≠ 0 ∧
      scalarToField proof.percentage_equality_proof.z_x • g +
        scalarToField proof.percentage_equality_proof.z_delta • h - ceq • cd ≠ 0 ∧
      scalarToField proof.percentage_equality_proof.z_x • g +
        scalarToField proof.percentage_equality_proof.z_claimed • h - ceq • cc ≠ 0 := by
  apply verify_direct_honest_iff transcript generators proof C_max C_delta C_claimed
    max_value g h cm cd cc _ _ _ state hG hH hCm hCd hCc hYm hYd hYc hcmax
  apply Or.inl
  exact ⟨rp, ceq, ymax, witness, rfl, rfl, rfl, by rw [subchallenge]; ring, response⟩

/-- **D, equality branch:** both real nonce sums and the simulated max announcement remain
explicit. Individual nonces and sub-challenges may be zero; cancellation remains possible. -/
theorem verify_direct_honest_eq_iff (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : PercentageWithCapProof)
    (C_max C_delta C_claimed : RistrettoPoint) (max_value : UInt64)
    (g h cm cd cc : Edwards.RistrettoGroup) (state : transcript.State)
    (x rd rc yx ydelta yclaimed : ZMod L)
    (hG : RistrettoRep generators.G g) (hH : RistrettoRep generators.H h)
    (hCm : RistrettoRep C_max cm) (hCd : RistrettoRep C_delta cd)
    (hCc : RistrettoRep C_claimed cc)
    (witnessDelta : cd = x • g + rd • h) (witnessClaimed : cc = x • g + rc • h)
    (hYm : EncodedPoint proof.percentage_max_proof.Y_max_proof
      (scalarToField proof.percentage_max_proof.z_max_proof • h -
        scalarToField proof.percentage_max_proof.c_max_proof •
          (cm - (max_value.toNat : ZMod L) • g)))
    (hYd : EncodedPoint proof.percentage_equality_proof.Y_delta (yx • g + ydelta • h))
    (hYc : EncodedPoint proof.percentage_equality_proof.Y_claimed (yx • g + yclaimed • h))
    (hcmax : proof.percentage_max_proof.c_max_proof.WF)
    (responseX : scalarToField proof.percentage_equality_proof.z_x = yx +
      (directChallenge transcript proof C_max C_delta C_claimed max_value state -
        scalarToField proof.percentage_max_proof.c_max_proof) * x)
    (responseDelta : scalarToField proof.percentage_equality_proof.z_delta = ydelta +
      (directChallenge transcript proof C_max C_delta C_claimed max_value state -
        scalarToField proof.percentage_max_proof.c_max_proof) * rd)
    (responseClaimed : scalarToField proof.percentage_equality_proof.z_claimed = yclaimed +
      (directChallenge transcript proof C_max C_delta C_claimed max_value state -
        scalarToField proof.percentage_max_proof.c_max_proof) * rc) :
    (verifyDirect transcript generators proof C_max C_delta C_claimed max_value state).1 =
        .ok () ↔
      cm ≠ 0 ∧ cd ≠ 0 ∧ cc ≠ 0 ∧
      scalarToField proof.percentage_max_proof.z_max_proof • h -
        scalarToField proof.percentage_max_proof.c_max_proof •
          (cm - (max_value.toNat : ZMod L) • g) ≠ 0 ∧
      yx • g + ydelta • h ≠ 0 ∧ yx • g + yclaimed • h ≠ 0 := by
  apply verify_direct_honest_iff transcript generators proof C_max C_delta C_claimed
    max_value g h cm cd cc _ _ _ state hG hH hCm hCd hCc hYm hYd hYc hcmax
  apply Or.inr
  refine ⟨x, rd, rc, _, yx, ydelta, yclaimed, witnessDelta, witnessClaimed,
    rfl, rfl, rfl, ?_, responseX, responseDelta, responseClaimed⟩
  ring

/-- Any honestly encoded zero announcement rejects the direct verifier. No other input
validity, source guard, scalar invariant or transcript assumption is needed. -/
theorem verify_direct_reject_encoded_zero (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : PercentageWithCapProof)
    (C_max C_delta C_claimed : RistrettoPoint) (max_value : UInt64)
    (state : transcript.State)
    (zeroAnnouncement : EncodedPoint proof.percentage_max_proof.Y_max_proof 0 ∨
      EncodedPoint proof.percentage_equality_proof.Y_delta 0 ∨
      EncodedPoint proof.percentage_equality_proof.Y_claimed 0) :
    (verifyDirect transcript generators proof C_max C_delta C_claimed max_value state).1 ≠
      .ok () := by
  apply verifyDirect_reject_announcement_identity transcript generators proof C_max C_delta
    C_claimed max_value state
  rcases zeroAnnouncement with hm | hd | hc
  · exact Or.inl ((sigma_is_identity_encoding_of_encoded hm).mpr rfl)
  · exact Or.inr (Or.inl ((sigma_is_identity_encoding_of_encoded hd).mpr rfl))
  · exact Or.inr (Or.inr ((sigma_is_identity_encoding_of_encoded hc).mpr rfl))

/-- The honest max announcement with nonce zero is rejected, independently of every response
and every transcript challenge. Algebraic completeness still holds for this nonce. -/
theorem verify_direct_reject_max_zero_nonce (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : PercentageWithCapProof)
    (C_max C_delta C_claimed : RistrettoPoint) (max_value : UInt64)
    (h : Edwards.RistrettoGroup) (state : transcript.State)
    (encoded : EncodedPoint proof.percentage_max_proof.Y_max_proof ((0 : ZMod L) • h)) :
    (verifyDirect transcript generators proof C_max C_delta C_claimed max_value state).1 ≠
      .ok () := by
  apply verify_direct_reject_encoded_zero transcript generators proof C_max C_delta C_claimed
    max_value state
  exact Or.inl (by simpa only [zero_smul] using encoded)

/-- A cancelling real delta announcement is rejected even when its individual nonces are
nonzero. The algebraic equality-branch completeness theorem admits this exact case. -/
theorem verify_direct_reject_delta_cancellation (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : PercentageWithCapProof)
    (C_max C_delta C_claimed : RistrettoPoint) (max_value : UInt64)
    (g h : Edwards.RistrettoGroup) (yx ydelta : ZMod L) (state : transcript.State)
    (encoded : EncodedPoint proof.percentage_equality_proof.Y_delta (yx • g + ydelta • h))
    (cancellation : yx • g + ydelta • h = 0) :
    (verifyDirect transcript generators proof C_max C_delta C_claimed max_value state).1 ≠
      .ok () := by
  apply verify_direct_reject_encoded_zero transcript generators proof C_max C_delta C_claimed
    max_value state
  exact Or.inr (Or.inl (cancellation ▸ encoded))

end Solanalib.Math.SolanaZkSdk.PercentageWithCap
