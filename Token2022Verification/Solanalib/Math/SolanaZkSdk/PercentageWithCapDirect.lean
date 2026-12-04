import Solanalib.Math.Curve25519Dalek.RistrettoDecoding
import Solanalib.Math.Curve25519Dalek.RistrettoMsm
import Solanalib.Math.Curve25519Dalek.ScalarConstructors
import Solanalib.Math.Curve25519Dalek.ScalarOperations
import Solanalib.Math.SolanaZkSdk.PercentageWithCapAlgebra
import Solanalib.Math.SolanaZkSdk.SigmaCommon
import Solanalib.Specs.SolanaZkSdk.PercentageWithCap

/-!
# Direct percentage-with-cap verification

The bridge interprets the twelve source scalar coefficients and the actual Dalek Straus
result in the existing Ristretto quotient. Only the transmitted max sub-challenge needs a
canonicality premise: every response is normalized by the source multiplication or negation.
Challenge canonicality and the exact `u64` conversion are proved implementation facts.

The transcript observations below are total prefix definitions. A rejecting execution may
return before either challenge; the acceptance theorems identify these prefix observations
with the actual successful source path. No randomness or transcript security claim is made.
-/

namespace Solanalib.Math.SolanaZkSdk.PercentageWithCap

open Curve25519Dalek
open Solanalib.Specs.SolanaZkSdk
open Solanalib.Specs.Curve25519Dalek
open PercentageWithCapProof

/-- The complete successful-path prefix, also defined when the verifier would reject early. -/
def directTrace (transcript : SigmaTranscript) (proof : PercentageWithCapProof)
    (C_max C_delta C_claimed : RistrettoPoint) (max_value : UInt64)
    (state : transcript.State) : (Scalar.Value × Scalar.Value × Scalar.Value) × transcript.State :=
  challenges transcript proof
    (appendAnnouncements transcript proof
      (prepare transcript C_max C_delta C_claimed max_value state))

/-- The primary challenge at the total honest/source prefix. -/
def directChallenge (transcript : SigmaTranscript) (proof : PercentageWithCapProof)
    (C_max C_delta C_claimed : RistrettoPoint) (max_value : UInt64)
    (state : transcript.State) : ZMod L :=
  scalarToField (directTrace transcript proof C_max C_delta C_claimed max_value state).1.1

/-- The folding weight at the total successful-path prefix. -/
def directWeight (transcript : SigmaTranscript) (proof : PercentageWithCapProof)
    (C_max C_delta C_claimed : RistrettoPoint) (max_value : UInt64)
    (state : transcript.State) : ZMod L :=
  scalarToField (directTrace transcript proof C_max C_delta C_claimed max_value state).1.2.2

/-- The actual primary challenge is canonical by the direct 64-byte scalar reduction. -/
theorem challenges_c_wf (transcript : SigmaTranscript) (proof : PercentageWithCapProof)
    (state : transcript.State) : (challenges transcript proof state).1.1.WF := by
  exact sigma_challenge_wf transcript state "c"

/-- Every actual coefficient meets the direct MSM representation bound. No scalar response
canonicality is needed: each is multiplied or negated before entering the MSM. -/
theorem checkScalars_wf (proof : PercentageWithCapProof) (m c_equality w : Scalar.Value)
    (hcmax : proof.percentage_max_proof.c_max_proof.WF) :
    ∀ i : Fin 12, (checkScalars proof m c_equality w)[i.val].WF := by
  intro i
  fin_cases i <;> dsimp [checkScalars]
  · exact hcmax
  · exact scalar_mul_wf _ _
  · exact scalar_neg_wf _
  · exact scalar_one_wf
  · exact scalar_mul_wf _ _
  · exact scalar_mul_wf _ _
  · exact scalar_mul_wf _ _
  · exact scalar_neg_wf _
  · exact scalar_mul_wf _ _
  · exact scalar_mul_wf _ _
  · exact scalar_mul_wf _ _
  · exact scalar_neg_wf _

/-- The twelve source terms represent the signed percentage fold. All source point and
scalar operations are proved; this theorem carries no abstract MSM assumption. -/
theorem check_rep (generators : SigmaGenerators) (proof : PercentageWithCapProof)
    (C_max C_delta C_claimed Y_max Y_delta Y_claimed : RistrettoPoint) (max_value : UInt64)
    (g h cm cd cc ym yd yc : Edwards.RistrettoGroup) (c w : Scalar.Value)
    (hG : RistrettoRep generators.G g) (hH : RistrettoRep generators.H h)
    (hCm : RistrettoRep C_max cm) (hCd : RistrettoRep C_delta cd)
    (hCc : RistrettoRep C_claimed cc) (hYm : RistrettoRep Y_max ym)
    (hYd : RistrettoRep Y_delta yd) (hYc : RistrettoRep Y_claimed yc)
    (hc : c.WF) (hcmax : proof.percentage_max_proof.c_max_proof.WF) :
    RistrettoRep (RistrettoPoint.vartimeMultiscalarMulN
      (checkScalars proof (Scalar.from_u64 max_value)
        (Scalar.sub c proof.percentage_max_proof.c_max_proof) w)
      (checkPoints generators C_max C_delta C_claimed Y_max Y_delta Y_claimed))
      (folded g h cm cd cc (max_value.toNat : ZMod L) ym yd yc (scalarToField c)
        (scalarToField proof.percentage_max_proof.c_max_proof)
        (scalarToField proof.percentage_max_proof.z_max_proof)
        (scalarToField proof.percentage_equality_proof.z_x)
        (scalarToField proof.percentage_equality_proof.z_delta)
        (scalarToField proof.percentage_equality_proof.z_claimed) (scalarToField w)) := by
  have pointReps : ∀ i : Fin 12,
      RistrettoRep (checkPoints generators C_max C_delta C_claimed Y_max Y_delta Y_claimed)[i.val]
        (![cm, g, h, ym, g, h, cd, yd, g, h, cc, yc] i) := by
    intro i
    fin_cases i <;> dsimp [checkPoints] <;> assumption
  have result := ristretto_msm_repN (checkScalars proof (Scalar.from_u64 max_value)
    (Scalar.sub c proof.percentage_max_proof.c_max_proof) w)
    (checkPoints generators C_max C_delta C_claimed Y_max Y_delta Y_claimed)
    ![cm, g, h, ym, g, h, cd, yd, g, h, cc, yc] pointReps
    (checkScalars_wf proof _ _ w hcmax)
  convert result using 1
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  dsimp [checkScalars]
  simp only [scalar_mul_value, (scalar_neg_value _).2, scalar_one_value,
    scalar_from_u64_value, scalar_sub_value c _ hc hcmax]
  unfold folded residualMax residualDelta residualClaimed
  module

/-- After actual guards and decoding, direct success is exactly the folded equation. -/
theorem verify_direct_ok_iff_folded (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : PercentageWithCapProof)
    (C_max C_delta C_claimed Y_max Y_delta Y_claimed : RistrettoPoint) (max_value : UInt64)
    (g h cm cd cc ym yd yc : Edwards.RistrettoGroup) (state : transcript.State)
    (hG : RistrettoRep generators.G g) (hH : RistrettoRep generators.H h)
    (hCm : RistrettoRep C_max cm) (hCd : RistrettoRep C_delta cd)
    (hCc : RistrettoRep C_claimed cc) (hYm : RistrettoRep Y_max ym)
    (hYd : RistrettoRep Y_delta yd) (hYc : RistrettoRep Y_claimed yc)
    (hcmax : proof.percentage_max_proof.c_max_proof.WF)
    (guards : RawGuards proof C_max C_delta C_claimed)
    (decoded : decodeAnnouncements proof = some (Y_max, Y_delta, Y_claimed)) :
    (verifyDirect transcript generators proof C_max C_delta C_claimed max_value state).1 =
        .ok () ↔
      folded g h cm cd cc (max_value.toNat : ZMod L) ym yd yc
        (directChallenge transcript proof C_max C_delta C_claimed max_value state)
        (scalarToField proof.percentage_max_proof.c_max_proof)
        (scalarToField proof.percentage_max_proof.z_max_proof)
        (scalarToField proof.percentage_equality_proof.z_x)
        (scalarToField proof.percentage_equality_proof.z_delta)
        (scalarToField proof.percentage_equality_proof.z_claimed)
        (directWeight transcript proof C_max C_delta C_claimed max_value state) = 0 := by
  rw [verifyDirect_of_guards_decode transcript generators proof C_max C_delta C_claimed
    max_value Y_max Y_delta Y_claimed state guards decoded, finish_ok_iff]
  exact ristretto_is_identity_iff (check_rep generators proof C_max C_delta C_claimed
    Y_max Y_delta Y_claimed max_value g h cm cd cc ym yd yc _ _ hG hH hCm hCd hCc hYm hYd hYc
    (challenges_c_wf transcript proof _) hcmax)

/-- **A, one execution:** success supplies every guard, all three decodings, and the signed
fold at the actual observed challenges. Successful announcement decoding is a conclusion. -/
theorem verify_direct_fold_of_accept (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : PercentageWithCapProof)
    (C_max C_delta C_claimed : RistrettoPoint) (max_value : UInt64)
    (g h cm cd cc : Edwards.RistrettoGroup) (state : transcript.State)
    (hG : RistrettoRep generators.G g) (hH : RistrettoRep generators.H h)
    (hCm : RistrettoRep C_max cm) (hCd : RistrettoRep C_delta cd)
    (hCc : RistrettoRep C_claimed cc)
    (hcmax : proof.percentage_max_proof.c_max_proof.WF)
    (accepted : (verifyDirect transcript generators proof C_max C_delta C_claimed
      max_value state).1 = .ok ()) :
    RawGuards proof C_max C_delta C_claimed ∧
    ∃ (Y_max Y_delta Y_claimed : RistrettoPoint) (ym yd yc : Edwards.RistrettoGroup),
      decodeAnnouncements proof = some (Y_max, Y_delta, Y_claimed) ∧
      RistrettoRep Y_max ym ∧ RistrettoRep Y_delta yd ∧ RistrettoRep Y_claimed yc ∧
      folded g h cm cd cc (max_value.toNat : ZMod L) ym yd yc
        (directChallenge transcript proof C_max C_delta C_claimed max_value state)
        (scalarToField proof.percentage_max_proof.c_max_proof)
        (scalarToField proof.percentage_max_proof.z_max_proof)
        (scalarToField proof.percentage_equality_proof.z_x)
        (scalarToField proof.percentage_equality_proof.z_delta)
        (scalarToField proof.percentage_equality_proof.z_claimed)
        (directWeight transcript proof C_max C_delta C_claimed max_value state) = 0 := by
  obtain ⟨guards, Y_max, Y_delta, Y_claimed, decoded, _⟩ :=
    (verifyDirect_ok_iff transcript generators proof C_max C_delta C_claimed max_value state).mp
      accepted
  obtain ⟨hm, hd, hc⟩ := (decodeAnnouncements_eq_some_iff proof Y_max Y_delta Y_claimed).mp
    decoded
  obtain ⟨ym, hYm⟩ := ristretto_decompress_rep _ _ hm
  obtain ⟨yd, hYd⟩ := ristretto_decompress_rep _ _ hd
  obtain ⟨yc, hYc⟩ := ristretto_decompress_rep _ _ hc
  refine ⟨guards, Y_max, Y_delta, Y_claimed, ym, yd, yc, decoded, hYm, hYd, hYc, ?_⟩
  exact (verify_direct_ok_iff_folded transcript generators proof C_max C_delta C_claimed
    Y_max Y_delta Y_claimed max_value g h cm cd cc ym yd yc state hG hH hCm hCd hCc
    hYm hYd hYc hcmax guards decoded).mp accepted

/-- **A:** three accepting executions with the same primary challenge and distinct folding
weights imply all documented equations. The folding weights may include zero. The availability
of this run family is the explicit experiment premise, not a Fiat–Shamir security theorem. -/
theorem verify_direct_pointA (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : PercentageWithCapProof)
    (C_max C_delta C_claimed : RistrettoPoint) (max_value : UInt64)
    (g h cm cd cc : Edwards.RistrettoGroup) (states : Fin 3 → transcript.State)
    (hG : RistrettoRep generators.G g) (hH : RistrettoRep generators.H h)
    (hCm : RistrettoRep C_max cm) (hCd : RistrettoRep C_delta cd)
    (hCc : RistrettoRep C_claimed cc)
    (hcmax : proof.percentage_max_proof.c_max_proof.WF) (c : ZMod L)
    (sameChallenge : ∀ i : Fin 3,
      directChallenge transcript proof C_max C_delta C_claimed max_value (states i) = c)
    (distinctWeights : Function.Injective fun i : Fin 3 =>
      directWeight transcript proof C_max C_delta C_claimed max_value (states i))
    (accepted : ∀ i : Fin 3,
      (verifyDirect transcript generators proof C_max C_delta C_claimed max_value
        (states i)).1 = .ok ()) :
    RawGuards proof C_max C_delta C_claimed ∧
    ∃ (Y_max Y_delta Y_claimed : RistrettoPoint) (ym yd yc : Edwards.RistrettoGroup),
      decodeAnnouncements proof = some (Y_max, Y_delta, Y_claimed) ∧
      RistrettoRep Y_max ym ∧ RistrettoRep Y_delta yd ∧ RistrettoRep Y_claimed yc ∧
      accepts g h cm cd cc (max_value.toNat : ZMod L) ym yd yc c
        (scalarToField proof.percentage_max_proof.c_max_proof)
        (scalarToField proof.percentage_max_proof.z_max_proof)
        (scalarToField proof.percentage_equality_proof.z_x)
        (scalarToField proof.percentage_equality_proof.z_delta)
        (scalarToField proof.percentage_equality_proof.z_claimed) := by
  obtain ⟨guards, Y_max, Y_delta, Y_claimed, ym, yd, yc, decoded, hYm, hYd, hYc, _⟩ :=
    verify_direct_fold_of_accept transcript generators proof C_max C_delta C_claimed
      max_value g h cm cd cc (states 0) hG hH hCm hCd hCc hcmax (accepted 0)
  have hf : ∀ i : Fin 3,
      folded g h cm cd cc (max_value.toNat : ZMod L) ym yd yc c
        (scalarToField proof.percentage_max_proof.c_max_proof)
        (scalarToField proof.percentage_max_proof.z_max_proof)
        (scalarToField proof.percentage_equality_proof.z_x)
        (scalarToField proof.percentage_equality_proof.z_delta)
        (scalarToField proof.percentage_equality_proof.z_claimed)
        (directWeight transcript proof C_max C_delta C_claimed max_value (states i)) = 0 := by
    intro i
    have fold := (verify_direct_ok_iff_folded transcript generators proof
      C_max C_delta C_claimed Y_max Y_delta Y_claimed max_value g h cm cd cc ym yd yc
      (states i) hG hH hCm hCd hCc hYm hYd hYc hcmax guards decoded).mp (accepted i)
    rwa [sameChallenge i] at fold
  refine ⟨guards, Y_max, Y_delta, Y_claimed, ym, yd, yc, decoded, hYm, hYd, hYc, ?_⟩
  exact accepts_of_three_folds g h (distinctWeights.ne (by decide : (0 : Fin 3) ≠ 1))
    (distinctWeights.ne (by decide : (0 : Fin 3) ≠ 2))
    (distinctWeights.ne (by decide : (1 : Fin 3) ≠ 2)) (hf 0) (hf 1) (hf 2)

/-- **B:** the documented equations imply direct success under precisely the source guards
and representation facts. There are no nonce, distinct-weight or nonzero-scalar premises. -/
theorem verify_direct_pointB_decoded (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : PercentageWithCapProof)
    (C_max C_delta C_claimed Y_max Y_delta Y_claimed : RistrettoPoint) (max_value : UInt64)
    (g h cm cd cc ym yd yc : Edwards.RistrettoGroup) (state : transcript.State)
    (hG : RistrettoRep generators.G g) (hH : RistrettoRep generators.H h)
    (hCm : RistrettoRep C_max cm) (hCd : RistrettoRep C_delta cd)
    (hCc : RistrettoRep C_claimed cc) (hYm : RistrettoRep Y_max ym)
    (hYd : RistrettoRep Y_delta yd) (hYc : RistrettoRep Y_claimed yc)
    (hcmax : proof.percentage_max_proof.c_max_proof.WF)
    (sourceGuards : RawGuards proof C_max C_delta C_claimed)
    (decoded : decodeAnnouncements proof = some (Y_max, Y_delta, Y_claimed))
    (equations : accepts g h cm cd cc (max_value.toNat : ZMod L) ym yd yc
      (directChallenge transcript proof C_max C_delta C_claimed max_value state)
      (scalarToField proof.percentage_max_proof.c_max_proof)
      (scalarToField proof.percentage_max_proof.z_max_proof)
      (scalarToField proof.percentage_equality_proof.z_x)
      (scalarToField proof.percentage_equality_proof.z_delta)
      (scalarToField proof.percentage_equality_proof.z_claimed)) :
    (verifyDirect transcript generators proof C_max C_delta C_claimed max_value state).1 =
      .ok () := by
  apply (verify_direct_ok_iff_folded transcript generators proof C_max C_delta C_claimed
    Y_max Y_delta Y_claimed max_value g h cm cd cc ym yd yc state hG hH hCm hCd hCc
    hYm hYd hYc hcmax sourceGuards decoded).mpr
  exact folded_of_accepts g h equations _

end Solanalib.Math.SolanaZkSdk.PercentageWithCap
