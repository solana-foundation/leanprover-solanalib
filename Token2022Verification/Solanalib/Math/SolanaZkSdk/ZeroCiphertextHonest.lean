import Solanalib.Math.SolanaZkSdk.ZeroCiphertextDirect
import Solanalib.Math.SolanaZkSdk.SigmaCommon

/-!
# Honest zero-ciphertext proofs and the completeness gap

Honesty records the witness, honest point formulas and response formula. It does not include
identity guards. The direct compression and decoding results discharge the encoding
obligations. Honest verification succeeds exactly when the commitment and nonce are nonzero;
for an encryption of zero, this is exactly a nonzero opening and nonce.
-/

namespace Solanalib.Math.SolanaZkSdk.ZeroCiphertext

open Curve25519Dalek
open Solanalib.Specs.SolanaZkSdk
open Solanalib.Specs.Curve25519Dalek

/-- The direct verifier accepts valid encodings exactly when its guards and folded check hold.
Honest encodings include zero, so this equivalence does not exclude rejected constructor data. -/
theorem verify_direct_ok_iff_encoded (transcript : SigmaTranscript)
    (proof : ZeroCiphertextProof) (H P C D : RistrettoPoint)
    (h p ct d yp yd : Edwards.RistrettoGroup) (state : transcript.State)
    (hH : RistrettoRep H h) (hP : RistrettoRep P p) (hC : RistrettoRep C ct)
    (hD : RistrettoRep D d) (hz : proof.z.WF)
    (encodedP : EncodedPoint proof.Y_P yp) (encodedD : EncodedPoint proof.Y_D yd) :
    (proof.verifyDirect transcript H P C D state).1 = .ok () ↔
      Guards p ct d yp ∧
      folded h p ct d yp yd (directChallenge transcript proof P C D state)
        (scalarToField proof.z) (directWeight transcript proof P C D state) = 0 := by
  obtain ⟨YP, decodedP, repP⟩ := encoded_point_decode encodedP
  obtain ⟨YD, decodedD, repD⟩ := encoded_point_decode encodedD
  have guardP : P.isIdentity = false ↔ p ≠ 0 := by
    simp only [Bool.eq_false_iff, ne_eq, ristretto_is_identity_iff hP]
  have guardC : C.isIdentity = false ↔ ct ≠ 0 := by
    simp only [Bool.eq_false_iff, ne_eq, ristretto_is_identity_iff hC]
  have guardD : D.isIdentity = false ↔ d ≠ 0 := by
    simp only [Bool.eq_false_iff, ne_eq, ristretto_is_identity_iff hD]
  have guardYP := sigma_is_identity_encoding_false_of_encoded encodedP
  constructor
  · intro accepted
    obtain ⟨gP, gC, gD, gYP, _⟩ :=
      (ZeroCiphertextProof.verify_ok_iff_path transcript H proof P C D state).mp accepted
    refine ⟨⟨guardP.mp gP, guardC.mp gC, guardD.mp gD, guardYP.mp gYP⟩, ?_⟩
    exact (verify_direct_ok_iff_fold transcript proof H P C D YP YD h p ct d yp yd state
      hH hP hC hD repP repD hz ⟨gP, gC, gD⟩ gYP decodedP decodedD).mp accepted
  · rintro ⟨⟨gP, gC, gD, gYP⟩, fold⟩
    exact (verify_direct_ok_iff_fold transcript proof H P C D YP YD h p ct d yp yd state
      hH hP hC hD repP repD hz ⟨guardP.mpr gP, guardC.mpr gC, guardD.mpr gD⟩
      (guardYP.mpr gYP) decodedP decodedD).mpr fold

/-- **B:** the documented equations and the exact source guards suffice for direct success.
The source decoder laws discharge decoding for honest encodings, including identity `Y_D`. -/
theorem verify_direct_pointB (transcript : SigmaTranscript)
    (proof : ZeroCiphertextProof) (H P C D : RistrettoPoint)
    (h p ct d yp yd : Edwards.RistrettoGroup) (state : transcript.State)
    (hH : RistrettoRep H h) (hP : RistrettoRep P p) (hC : RistrettoRep C ct)
    (hD : RistrettoRep D d) (hz : proof.z.WF)
    (encodedP : EncodedPoint proof.Y_P yp) (encodedD : EncodedPoint proof.Y_D yd)
    (guards : Guards p ct d yp)
    (documented : accepts h p ct d yp yd (directChallenge transcript proof P C D state)
      (scalarToField proof.z)) :
    (proof.verifyDirect transcript H P C D state).1 = .ok () := by
  apply (verify_direct_ok_iff_encoded transcript proof H P C D h p ct d yp yd state
    hH hP hC hD hz encodedP encodedD).mpr
  exact ⟨guards, folded_eq_zero_of_accepts h p ct d yp yd _ _ documented _⟩

/-- **D:** honest formulas give an exact acceptance classification, for every nonce.
Only `H ≠ 0` and the witness are used to derive the public-key and handle guards. The
remaining commitment and nonce conditions occur in the conclusion, not in the hypotheses. -/
theorem verify_direct_honest_iff (transcript : SigmaTranscript)
    (proof : ZeroCiphertextProof) (H P C D : RistrettoPoint)
    (h p ct d : Edwards.RistrettoGroup) (state : transcript.State)
    (hH : RistrettoRep H h) (hP : RistrettoRep P p) (hC : RistrettoRep C ct)
    (hD : RistrettoRep D d) (hz : proof.z.WF) (secret nonce : ZMod L)
    (generatorNonzero : h ≠ 0) (witness : Witness h p ct d secret)
    (honestP : EncodedPoint proof.Y_P (nonce • p))
    (honestD : EncodedPoint proof.Y_D (nonce • d))
    (response : scalarToField proof.z =
      directChallenge transcript proof P C D state * secret + nonce) :
    (proof.verifyDirect transcript H P C D state).1 = .ok () ↔ ct ≠ 0 ∧ nonce ≠ 0 := by
  rw [verify_direct_ok_iff_encoded transcript proof H P C D h p ct d
    (nonce • p) (nonce • d) state hH hP hC hD hz honestP honestD, response]
  have documented := completeness h p ct d secret witness
    (directChallenge transcript proof P C D state) nonce
  rw [folded_eq_zero_of_accepts h p ct d (nonce • p) (nonce • d) _ _ documented _]
  exact (and_iff_left rfl).trans
    (honest_guards_iff h p ct d secret nonce generatorNonzero witness)

/-- **D, zero-value encryption:** source acceptance needs both a nonzero opening and nonce.
The source constructor permits zero values for either random scalar. -/
theorem verify_direct_honest_opening_iff (transcript : SigmaTranscript)
    (proof : ZeroCiphertextProof) (H P C D : RistrettoPoint)
    (h p ct d : Edwards.RistrettoGroup) (state : transcript.State)
    (hH : RistrettoRep H h) (hP : RistrettoRep P p) (hC : RistrettoRep C ct)
    (hD : RistrettoRep D d) (hz : proof.z.WF) (secret nonce opening : ZMod L)
    (generatorNonzero : h ≠ 0) (witness : Witness h p ct d secret)
    (commitment : ct = opening • h)
    (honestP : EncodedPoint proof.Y_P (nonce • p))
    (honestD : EncodedPoint proof.Y_D (nonce • d))
    (response : scalarToField proof.z =
      directChallenge transcript proof P C D state * secret + nonce) :
    (proof.verifyDirect transcript H P C D state).1 = .ok () ↔
      opening ≠ 0 ∧ nonce ≠ 0 := by
  rw [verify_direct_honest_iff transcript proof H P C D h p ct d state
    hH hP hC hD hz secret nonce generatorNonzero witness honestP honestD response, commitment]
  simp only [ne_eq, smul_eq_zero, generatorNonzero, or_false]

/-- An honestly encoded zero announcement is rejected without assumptions on other inputs. -/
theorem verify_direct_encoded_zero_rejects (transcript : SigmaTranscript)
    (proof : ZeroCiphertextProof) (H P C D : RistrettoPoint) (state : transcript.State)
    (encodedZero : EncodedPoint proof.Y_P 0) :
    (proof.verifyDirect transcript H P C D state).1 ≠ .ok () := by
  apply ZeroCiphertextProof.verify_not_ok_of_announcement_identity
  exact (sigma_is_identity_encoding_of_encoded encodedZero).mpr rfl

/-- A zero commitment rejects before context hashing, independently of the nonce and response. -/
theorem verify_direct_zero_commitment_rejects (transcript : SigmaTranscript)
    (proof : ZeroCiphertextProof) (H P C D : RistrettoPoint) (state : transcript.State)
    (zeroCommitment : RistrettoRep C 0) :
    proof.verifyDirect transcript H P C D state = (.error ⟨.IdentityPoint⟩, state) := by
  apply ZeroCiphertextProof.verify_reject_of_public_identity
  exact Or.inr (Or.inl ((ristretto_is_identity_iff zeroCommitment).mpr rfl))

end Solanalib.Math.SolanaZkSdk.ZeroCiphertext
