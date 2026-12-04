import Solanalib.Math.Curve25519Dalek.RistrettoRepFacts
import Solanalib.Math.Curve25519Dalek.ScalarConstructors
import Solanalib.Math.Curve25519Dalek.ScalarWide
import Solanalib.Specs.SolanaZkSdk.SigmaCommon

/-!
# Shared facts for the direct sigma-proof verifiers

The challenge theorems describe the actual 64 transcript bytes and the proved Dalek
reduction. The byte-identity test is kept separate from representation and honest data.
-/

namespace Solanalib.Math.SolanaZkSdk

open Curve25519Dalek
open Solanalib.Specs.SolanaZkSdk
open Solanalib.Specs.Curve25519Dalek

/-- Every challenge produced by the actual helper is a canonical source scalar. -/
theorem sigma_challenge_wf (transcript : SigmaTranscript) (state : transcript.State)
    (label : String) : (Sigma.challengeScalar transcript state label).1.WF := by
  cases result : transcript.challengeBytes state label.toUTF8.toList with
  | mk bytes next =>
    simpa only [Sigma.challengeScalar, result] using scalar_wide_wf bytes

/-- A challenge denotes all 64 bytes observed at this transcript state, reduced modulo `L`. -/
theorem sigma_challenge_value (transcript : SigmaTranscript) (state : transcript.State)
    (label : String) :
    scalarToField (Sigma.challengeScalar transcript state label).1 =
      (bytesNat (transcript.challengeBytes state label.toUTF8.toList).1 : ZMod L) := by
  cases result : transcript.challengeBytes state label.toUTF8.toList with
  | mk bytes next =>
    simpa only [Sigma.challengeScalar, result] using scalar_wide_value bytes

/-- Scalar conversion preserves the exact state returned by the transcript challenge. -/
theorem sigma_challenge_state (transcript : SigmaTranscript) (state : transcript.State)
    (label : String) :
    (Sigma.challengeScalar transcript state label).2 =
      (transcript.challengeBytes state label.toUTF8.toList).2 := by
  cases result : transcript.challengeBytes state label.toUTF8.toList
  simp only [Sigma.challengeScalar, result]

/-- The source compressed-identity comparison tests equality of all 32 bytes. -/
theorem sigma_is_identity_encoding_iff (bytes : Vector UInt8 32) :
    Sigma.isIdentityEncoding bytes = true ↔ bytes = Sigma.compressedIdentity := by
  simp only [Sigma.isIdentityEncoding, decide_eq_true_eq, Vector.toList_inj]

/-- The complementary branch is exactly inequality with the source zero encoding. -/
theorem sigma_is_identity_encoding_false_iff (bytes : Vector UInt8 32) :
    Sigma.isIdentityEncoding bytes = false ↔ bytes ≠ Sigma.compressedIdentity := by
  simp only [Bool.eq_false_iff, ne_eq, sigma_is_identity_encoding_iff]

/-- Successful validation means precisely that the encoding is not the identity bytes. -/
theorem sigma_validate_ok_iff (transcript : SigmaTranscript) (state : transcript.State)
    (label : String) (bytes : Vector UInt8 32) :
    (Sigma.validateAndAppendPoint transcript state label bytes).1 = .ok () ↔
      bytes ≠ Sigma.compressedIdentity := by
  simp only [Sigma.validateAndAppendPoint]
  split
  · rename_i identity
    simp only [reduceCtorEq, false_iff]
    exact not_not.mpr ((sigma_is_identity_encoding_iff bytes).mp identity)
  · rename_i nonidentity
    simp only [true_iff]
    exact fun equal => nonidentity ((sigma_is_identity_encoding_iff bytes).mpr equal)

/-- The identity-byte branch returns the source validation error and preserves the state. -/
theorem sigma_validate_identity (transcript : SigmaTranscript) (state : transcript.State)
    (label : String) :
    Sigma.validateAndAppendPoint transcript state label Sigma.compressedIdentity =
      (.error .ValidationError, state) := by
  simp only [Sigma.validateAndAppendPoint,
    (sigma_is_identity_encoding_iff Sigma.compressedIdentity).mpr rfl, ↓reduceIte]

/-- A nonidentity encoding is appended with the exact source label and resulting state. -/
theorem sigma_validate_nonidentity (transcript : SigmaTranscript) (state : transcript.State)
    (label : String) (bytes : Vector UInt8 32) (nonidentity : bytes ≠ Sigma.compressedIdentity) :
    Sigma.validateAndAppendPoint transcript state label bytes =
      (.ok (), Sigma.appendCompressed transcript state label bytes) := by
  simp only [Sigma.validateAndAppendPoint,
    (sigma_is_identity_encoding_false_iff bytes).mpr nonidentity, Bool.false_eq_true, ↓reduceIte]

/-- Honest encoding translates the literal byte guard into the corresponding group equality. -/
theorem sigma_is_identity_encoding_of_encoded {bytes : Vector UInt8 32}
    {g : Edwards.RistrettoGroup} (encoded : EncodedPoint bytes g) :
    Sigma.isIdentityEncoding bytes = true ↔ g = 0 := by
  rw [sigma_is_identity_encoding_iff]
  exact encoded_point_identity_iff encoded

/-- A successful honest-encoding guard means the represented group element is nonzero. -/
theorem sigma_is_identity_encoding_false_of_encoded {bytes : Vector UInt8 32}
    {g : Edwards.RistrettoGroup} (encoded : EncodedPoint bytes g) :
    Sigma.isIdentityEncoding bytes = false ↔ g ≠ 0 := by
  simp only [Bool.eq_false_iff, ne_eq, sigma_is_identity_encoding_of_encoded encoded]

/-- Validation of honestly compressed data succeeds exactly for nonzero group values. -/
theorem sigma_validate_encoded_iff (transcript : SigmaTranscript) (state : transcript.State)
    (label : String) {bytes : Vector UInt8 32} {g : Edwards.RistrettoGroup}
    (encoded : EncodedPoint bytes g) :
    (Sigma.validateAndAppendPoint transcript state label bytes).1 = .ok () ↔ g ≠ 0 := by
  rw [sigma_validate_ok_iff]
  simp only [Sigma.compressedIdentity, ne_eq, encoded_point_identity_iff encoded]

/-- An honestly encoded zero is rejected; honesty itself does not exclude this case. -/
theorem sigma_validate_encoded_zero (transcript : SigmaTranscript) (state : transcript.State)
    (label : String) {bytes : Vector UInt8 32} (encoded : EncodedPoint bytes 0) :
    Sigma.validateAndAppendPoint transcript state label bytes =
      (.error .ValidationError, state) := by
  have equality : bytes = Sigma.compressedIdentity :=
    (encoded_point_identity_iff encoded).mpr rfl
  rw [equality, sigma_validate_identity]

/-- Honest compression plus an explicit nonzero value discharges the source byte guard. -/
theorem sigma_validate_encoded_nonzero (transcript : SigmaTranscript) (state : transcript.State)
    (label : String) {bytes : Vector UInt8 32} {g : Edwards.RistrettoGroup}
    (encoded : EncodedPoint bytes g) (nonzero : g ≠ 0) :
    Sigma.validateAndAppendPoint transcript state label bytes =
      (.ok (), Sigma.appendCompressed transcript state label bytes) := by
  apply sigma_validate_nonidentity
  intro equality
  exact nonzero ((encoded_point_identity_iff encoded).mp equality)

end Solanalib.Math.SolanaZkSdk
