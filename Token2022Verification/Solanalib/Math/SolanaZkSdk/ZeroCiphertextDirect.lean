import Solanalib.Math.Curve25519Dalek.RistrettoDecoding
import Solanalib.Math.Curve25519Dalek.RistrettoOperations
import Solanalib.Math.Curve25519Dalek.ScalarOperations
import Solanalib.Math.SolanaZkSdk.ZeroCiphertextAlgebra
import Solanalib.Specs.SolanaZkSdk.ZeroCiphertextDirect

/-!
# Direct zero-ciphertext verifier equations

The six-term source check uses the proved constant-time radix-sixteen multiscalar
multiplication. Acceptance supplies both successful announcement decodings and the exact
folded equation at the observed transcript challenges. Two accepting executions at the same
primary challenge and distinct folding weights recover the documented pair of equations.
-/

namespace Solanalib.Math.SolanaZkSdk.ZeroCiphertext

open Curve25519Dalek
open Solanalib.Specs.SolanaZkSdk
open Solanalib.Specs.Curve25519Dalek

/-- Total primary-challenge prefix; it also describes the honest constructor on rejected data. -/
def directChallenge (transcript : SigmaTranscript) (proof : ZeroCiphertextProof)
    (P C D : RistrettoPoint) (state : transcript.State) : ZMod L :=
  scalarToField (ZeroCiphertextProof.challenges transcript proof P C D state).1

/-- Total weight prefix. On accepted data it is the source verifier weight. -/
def directWeight (transcript : SigmaTranscript) (proof : ZeroCiphertextProof)
    (P C D : RistrettoPoint) (state : transcript.State) : ZMod L :=
  scalarToField (ZeroCiphertextProof.challenges transcript proof P C D state).2.1

/-- The actual six-term constant-time check represents the folded documented residual. -/
theorem check_rep (proof : ZeroCiphertextProof) (H P C D YP YD : RistrettoPoint)
    (h p ct d yp yd : Edwards.RistrettoGroup) (c w : Scalar.Value)
    (hH : RistrettoRep H h) (hP : RistrettoRep P p) (hC : RistrettoRep C ct)
    (hD : RistrettoRep D d) (hYP : RistrettoRep YP yp) (hYD : RistrettoRep YD yd)
    (hz : proof.z.WF) :
    RistrettoRep (ZeroCiphertextProof.check proof H P C D YP YD c w)
      (folded h p ct d yp yd (scalarToField c) (scalarToField proof.z) (scalarToField w)) := by
  let scalars := #v[proof.z, Scalar.neg c, Scalar.neg Scalar.ONE,
    Scalar.mul w proof.z, Scalar.mul (Scalar.neg w) c, Scalar.neg w]
  have msm := ristretto_ct_msm_rep scalars #v[P, H, YP, D, C, YD] #v[p, h, yp, d, ct, yd]
    (by intro i; fin_cases i <;> assumption)
    (by
      intro i
      fin_cases i
      · exact hz
      · exact scalar_neg_wf c
      · exact scalar_neg_wf Scalar.ONE
      · exact scalar_mul_wf w proof.z
      · exact scalar_mul_wf (Scalar.neg w) c
      · exact scalar_neg_wf w)
  have sumValue :
      (∑ i : Fin 6, scalarToField scalars[i] • (#v[p, h, yp, d, ct, yd])[i]) =
        folded h p ct d yp yd (scalarToField c) (scalarToField proof.z) (scalarToField w) := by
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    change scalarToField proof.z • p + (scalarToField (Scalar.neg c) • h +
      (scalarToField (Scalar.neg Scalar.ONE) • yp +
        (scalarToField (Scalar.mul w proof.z) • d +
          (scalarToField (Scalar.mul (Scalar.neg w) c) • ct +
            scalarToField (Scalar.neg w) • yd)))) = _
    simp only [scalar_mul_value, (scalar_neg_value c).2, (scalar_neg_value w).2,
      (scalar_neg_value Scalar.ONE).2, scalar_one_value, folded]
    module
  rw [sumValue] at msm
  exact msm

/-- After the source guards and decoding pass, success is exactly the folded group equation. -/
theorem verify_direct_ok_iff_fold (transcript : SigmaTranscript)
    (proof : ZeroCiphertextProof) (H P C D YP YD : RistrettoPoint)
    (h p ct d yp yd : Edwards.RistrettoGroup) (state : transcript.State)
    (hH : RistrettoRep H h) (hP : RistrettoRep P p) (hC : RistrettoRep C ct)
    (hD : RistrettoRep D d) (hYP : RistrettoRep YP yp) (hYD : RistrettoRep YD yd)
    (hz : proof.z.WF)
    (publicGuards : P.isIdentity = false ∧ C.isIdentity = false ∧ D.isIdentity = false)
    (announcementGuard : Sigma.isIdentityEncoding proof.Y_P = false)
    (decodedP : RistrettoPoint.decompress proof.Y_P = some YP)
    (decodedD : RistrettoPoint.decompress proof.Y_D = some YD) :
    (proof.verifyDirect transcript H P C D state).1 = .ok () ↔
      folded h p ct d yp yd (directChallenge transcript proof P C D state)
        (scalarToField proof.z) (directWeight transcript proof P C D state) = 0 := by
  rw [ZeroCiphertextProof.verify_ok_iff_check transcript H proof P C D YP YD state
    publicGuards announcementGuard decodedP decodedD]
  exact ristretto_is_identity_iff (check_rep proof H P C D YP YD h p ct d yp yd
    (ZeroCiphertextProof.challenges transcript proof P C D state).1
    (ZeroCiphertextProof.challenges transcript proof P C D state).2.1
    hH hP hC hD hYP hYD hz)

/-- **A, one execution:** acceptance derives every guard, both decodings and the folded check.
The announcement representations are consequences of decoding, not caller assumptions. -/
theorem verify_direct_pointA_fold (transcript : SigmaTranscript)
    (proof : ZeroCiphertextProof) (H P C D : RistrettoPoint)
    (h p ct d : Edwards.RistrettoGroup) (state : transcript.State)
    (hH : RistrettoRep H h) (hP : RistrettoRep P p) (hC : RistrettoRep C ct)
    (hD : RistrettoRep D d) (hz : proof.z.WF)
    (accepted : (proof.verifyDirect transcript H P C D state).1 = .ok ()) :
    P.isIdentity = false ∧ C.isIdentity = false ∧ D.isIdentity = false ∧
      Sigma.isIdentityEncoding proof.Y_P = false ∧
      ∃ (YP YD : RistrettoPoint) (yp yd : Edwards.RistrettoGroup),
        RistrettoPoint.decompress proof.Y_P = some YP ∧
        RistrettoPoint.decompress proof.Y_D = some YD ∧
        RistrettoRep YP yp ∧ RistrettoRep YD yd ∧
        folded h p ct d yp yd (directChallenge transcript proof P C D state)
          (scalarToField proof.z) (directWeight transcript proof P C D state) = 0 := by
  obtain ⟨gP, gC, gD, gYP, YP, YD, decP, decD, check⟩ :=
    (ZeroCiphertextProof.verify_ok_iff_path transcript H proof P C D state).mp accepted
  obtain ⟨yp, repP⟩ := ristretto_decompress_rep proof.Y_P YP decP
  obtain ⟨yd, repD⟩ := ristretto_decompress_rep proof.Y_D YD decD
  refine ⟨gP, gC, gD, gYP, YP, YD, yp, yd, decP, decD, repP, repD, ?_⟩
  exact (ristretto_is_identity_iff (check_rep proof H P C D YP YD h p ct d yp yd
    (ZeroCiphertextProof.challenges transcript proof P C D state).1
    (ZeroCiphertextProof.challenges transcript proof P C D state).2.1
    hH hP hC hD repP repD hz)).mp check

/-- **A, documented equations:** two actual accepting executions, at the same primary
challenge and distinct folding weights, imply both equations for their shared decoded proof. -/
theorem verify_direct_pointA (transcript other : SigmaTranscript)
    (proof : ZeroCiphertextProof) (H P C D : RistrettoPoint)
    (h p ct d : Edwards.RistrettoGroup) (state : transcript.State) (otherState : other.State)
    (hH : RistrettoRep H h) (hP : RistrettoRep P p) (hC : RistrettoRep C ct)
    (hD : RistrettoRep D d) (hz : proof.z.WF)
    (sameChallenge : directChallenge transcript proof P C D state =
      directChallenge other proof P C D otherState)
    (distinctWeights : directWeight transcript proof P C D state ≠
      directWeight other proof P C D otherState)
    (accepted : (proof.verifyDirect transcript H P C D state).1 = .ok ())
    (otherAccepted : (proof.verifyDirect other H P C D otherState).1 = .ok ()) :
    ∃ (YP YD : RistrettoPoint) (yp yd : Edwards.RistrettoGroup),
      RistrettoPoint.decompress proof.Y_P = some YP ∧
      RistrettoPoint.decompress proof.Y_D = some YD ∧
      RistrettoRep YP yp ∧ RistrettoRep YD yd ∧
      accepts h p ct d yp yd (directChallenge transcript proof P C D state)
        (scalarToField proof.z) := by
  obtain ⟨gP, gC, gD, gYP, YP, YD, yp, yd, decP, decD, repP, repD, fold⟩ :=
    verify_direct_pointA_fold transcript proof H P C D h p ct d state hH hP hC hD hz accepted
  have otherFold := (verify_direct_ok_iff_fold other proof H P C D YP YD h p ct d yp yd
    otherState hH hP hC hD repP repD hz ⟨gP, gC, gD⟩ gYP decP decD).mp otherAccepted
  rw [← sameChallenge] at otherFold
  exact ⟨YP, YD, yp, yd, decP, decD, repP, repD,
    accepts_of_folded_eq_zero h p ct d yp yd _ _ _ _ distinctWeights fold otherFold⟩

/-- **B:** the documented equations imply success under precisely the source guards.
No nonzero challenge, nonzero weight, witness or nonce premise is needed. -/
theorem verify_direct_pointB_decoded (transcript : SigmaTranscript)
    (proof : ZeroCiphertextProof) (H P C D YP YD : RistrettoPoint)
    (h p ct d yp yd : Edwards.RistrettoGroup) (state : transcript.State)
    (hH : RistrettoRep H h) (hP : RistrettoRep P p) (hC : RistrettoRep C ct)
    (hD : RistrettoRep D d) (hYP : RistrettoRep YP yp) (hYD : RistrettoRep YD yd)
    (hz : proof.z.WF)
    (publicGuards : P.isIdentity = false ∧ C.isIdentity = false ∧ D.isIdentity = false)
    (announcementGuard : Sigma.isIdentityEncoding proof.Y_P = false)
    (decodedP : RistrettoPoint.decompress proof.Y_P = some YP)
    (decodedD : RistrettoPoint.decompress proof.Y_D = some YD)
    (documented : accepts h p ct d yp yd (directChallenge transcript proof P C D state)
      (scalarToField proof.z)) :
    (proof.verifyDirect transcript H P C D state).1 = .ok () := by
  apply (verify_direct_ok_iff_fold transcript proof H P C D YP YD h p ct d yp yd state
    hH hP hC hD hYP hYD hz publicGuards announcementGuard decodedP decodedD).mpr
  exact folded_eq_zero_of_accepts h p ct d yp yd _ _ documented _

end Solanalib.Math.SolanaZkSdk.ZeroCiphertext
