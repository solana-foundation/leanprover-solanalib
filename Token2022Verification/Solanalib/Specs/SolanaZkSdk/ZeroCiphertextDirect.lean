module

public import Solanalib.Specs.SolanaZkSdk.SigmaCommon
public import Solanalib.Specs.Curve25519Dalek.RistrettoOperations

@[expose] public section

/-!
# Direct zero-ciphertext verification

The transcript order, guards, decoding and six-term constant-time multiscalar multiplication
follow `zero_ciphertext.rs` at revision `509d67bb656a61f1be121a66afebb4338401ffb0`.
The two challenge draws use the direct wide scalar reduction. Merlin transitions and the
already constructed Pedersen generator remain explicit inputs.
-/

namespace Solanalib.Specs.SolanaZkSdk

open Curve25519Dalek

/-- The source newtype around the shared verification error. -/
structure ZeroCiphertextProofVerificationError where
  /-- The wrapped source verification error. -/
  cause : SigmaProofVerificationError
  deriving DecidableEq, Repr

/-- Stored compressed announcements and canonical-parser scalar response. -/
structure ZeroCiphertextProof where
  /-- Announcement for the public-key equation. Only this announcement has an identity guard. -/
  Y_P : Vector UInt8 32
  /-- Announcement for the ciphertext equation. Its identity encoding is permitted. -/
  Y_D : Vector UInt8 32
  /-- Stored response bytes; canonical parsing is an independent entry-point obligation. -/
  z : Scalar.Value
  deriving DecidableEq, Repr

namespace ZeroCiphertextProof

/-- Hash the source public-key and ciphertext bytes, then append the protocol domain. -/
def prepare (transcript : SigmaTranscript) (P C D : RistrettoPoint)
    (state : transcript.State) : transcript.State :=
  let state := Sigma.appendPoint transcript state "pubkey" P
  let state := Sigma.appendMessage transcript state "ciphertext"
    (C.compress.toList ++ D.compress.toList)
  Sigma.domainSep transcript state "zero-ciphertext-proof"

/-- The transcript prefix of the honest constructor, including identity announcements.
The verifier uses this prefix only after its announcement validation has passed. -/
def challengePrefix (transcript : SigmaTranscript) (proof : ZeroCiphertextProof)
    (state : transcript.State) : Scalar.Value × transcript.State :=
  let state := Sigma.appendCompressed transcript state "Y_P" proof.Y_P
  let state := Sigma.appendCompressed transcript state "Y_D" proof.Y_D
  Sigma.challengeScalar transcript state "c"

/-- The transcript continuation after the primary challenge includes the complete response. -/
def weightPrefix (transcript : SigmaTranscript) (proof : ZeroCiphertextProof)
    (state : transcript.State) : Scalar.Value × transcript.State :=
  let state := Sigma.appendScalar transcript state "z" proof.z
  Sigma.challengeScalar transcript state "w"

/-- Both source challenges and the state after squeezing the folding weight. -/
def challenges (transcript : SigmaTranscript) (proof : ZeroCiphertextProof)
    (P C D : RistrettoPoint) (state : transcript.State) :
    Scalar.Value × Scalar.Value × transcript.State :=
  let (c, state) := challengePrefix transcript proof (prepare transcript P C D state)
  let (w, state) := weightPrefix transcript proof state
  (c, w, state)

/-- The source MSM receives the weight negation already computed before decoding. -/
def checkWithNegatedWeight (proof : ZeroCiphertextProof) (H P C D Y_P Y_D : RistrettoPoint)
    (c w wNegated : Scalar.Value) : RistrettoPoint :=
  RistrettoPoint.multiscalarMulN
    #v[proof.z, Scalar.neg c, Scalar.neg Scalar.ONE, Scalar.mul w proof.z,
      Scalar.mul wNegated c, wNegated]
    #v[P, H, Y_P, D, C, Y_D]

/-- The complete six-term source check, including the weight negation. -/
def check (proof : ZeroCiphertextProof) (H P C D Y_P Y_D : RistrettoPoint)
    (c w : Scalar.Value) : RistrettoPoint :=
  checkWithNegatedWeight proof H P C D Y_P Y_D c w (Scalar.neg w)

/-- The unchanged source verifier, including the state retained by every error path. -/
def verifyDirect (transcript : SigmaTranscript) (H : RistrettoPoint)
    (proof : ZeroCiphertextProof) (P C D : RistrettoPoint) (state : transcript.State) :
    Except ZeroCiphertextProofVerificationError Unit × transcript.State :=
  if P.isIdentity || C.isIdentity || D.isIdentity then
    (.error ⟨.IdentityPoint⟩, state)
  else
    let prepared := prepare transcript P C D state
    if Sigma.isIdentityEncoding proof.Y_P then
      (.error ⟨.Transcript .ValidationError⟩, prepared)
    else
      let (c, state) := challengePrefix transcript proof prepared
      let (w, state) := weightPrefix transcript proof state
      let wNegated := Scalar.neg w
      match RistrettoPoint.decompress proof.Y_P with
      | none => (.error ⟨.Deserialization⟩, state)
      | some Y_P =>
        match RistrettoPoint.decompress proof.Y_D with
        | none => (.error ⟨.Deserialization⟩, state)
        | some Y_D =>
          if (checkWithNegatedWeight proof H P C D Y_P Y_D c w wNegated).isIdentity then
            (.ok (), state)
          else (.error ⟨.AlgebraicRelation⟩, state)

/-- The deterministic arithmetic and transcript part of `new`, with its random nonce supplied.
There is no rejection sampling or nonzero-nonce check in the source constructor. Random
sampling and clearing mutable nonce storage lie outside this pure function. -/
def createWithNonce (transcript : SigmaTranscript) (P C D : RistrettoPoint)
    (secret nonce : Scalar.Value) (state : transcript.State) :
    ZeroCiphertextProof × transcript.State :=
  let state := prepare transcript P C D state
  let Y_P := (RistrettoPoint.scalarMul nonce P).compress
  let Y_D := (RistrettoPoint.scalarMul nonce D).compress
  let state := Sigma.appendCompressed transcript state "Y_P" Y_P
  let state := Sigma.appendCompressed transcript state "Y_D" Y_D
  let (c, state) := Sigma.challengeScalar transcript state "c"
  let z := Scalar.add (Scalar.mul c secret) nonce
  let proof : ZeroCiphertextProof := ⟨Y_P, Y_D, z⟩
  let (_, state) := weightPrefix transcript proof state
  (proof, state)

/-- **C:** each public identity check rejects before changing the transcript.
The other public points and all proof bytes are unrestricted. -/
theorem verify_reject_of_public_identity (transcript : SigmaTranscript) (H : RistrettoPoint)
    (proof : ZeroCiphertextProof) (P C D : RistrettoPoint) (state : transcript.State)
    (identity : P.isIdentity = true ∨ C.isIdentity = true ∨ D.isIdentity = true) :
    proof.verifyDirect transcript H P C D state = (.error ⟨.IdentityPoint⟩, state) := by
  rcases identity with identity | identity | identity <;> simp [verifyDirect, identity]

/-- Exact announcement-guard error and state when the preceding public guards pass. -/
theorem verify_reject_of_announcement_identity (transcript : SigmaTranscript)
    (H : RistrettoPoint) (proof : ZeroCiphertextProof) (P C D : RistrettoPoint)
    (state : transcript.State) (publicGuards :
      P.isIdentity = false ∧ C.isIdentity = false ∧ D.isIdentity = false)
    (identity : Sigma.isIdentityEncoding proof.Y_P = true) :
    proof.verifyDirect transcript H P C D state =
      (.error ⟨.Transcript .ValidationError⟩, prepare transcript P C D state) := by
  simp only [verifyDirect, publicGuards.1, publicGuards.2.1, publicGuards.2.2,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, identity]

/-- **C:** the guarded announcement rejects for arbitrary remaining input bytes and points. -/
theorem verify_not_ok_of_announcement_identity (transcript : SigmaTranscript)
    (H : RistrettoPoint) (proof : ZeroCiphertextProof) (P C D : RistrettoPoint)
    (state : transcript.State) (identity : Sigma.isIdentityEncoding proof.Y_P = true) :
    (proof.verifyDirect transcript H P C D state).1 ≠ .ok () := by
  simp only [verifyDirect, identity]
  split <;> simp

/-- Once the actual guards and both decoding steps pass, success is the single source test. -/
theorem verify_ok_iff_check (transcript : SigmaTranscript) (H : RistrettoPoint)
    (proof : ZeroCiphertextProof) (P C D Y_P Y_D : RistrettoPoint)
    (state : transcript.State) (publicGuards :
      P.isIdentity = false ∧ C.isIdentity = false ∧ D.isIdentity = false)
    (announcementGuard : Sigma.isIdentityEncoding proof.Y_P = false)
    (decodedP : RistrettoPoint.decompress proof.Y_P = some Y_P)
    (decodedD : RistrettoPoint.decompress proof.Y_D = some Y_D) :
    (proof.verifyDirect transcript H P C D state).1 = .ok () ↔
      (check proof H P C D Y_P Y_D
        (challenges transcript proof P C D state).1
        (challenges transcript proof P C D state).2.1).isIdentity = true := by
  simp only [verifyDirect, challenges, check, publicGuards.1, publicGuards.2.1, publicGuards.2.2,
    Bool.or_false, Bool.false_eq_true, ↓reduceIte, announcementGuard, decodedP, decodedD]
  split <;> simp_all

/-- Acceptance exposes every source guard and both successful decoding steps.
No validity assumption is needed to inspect the control flow. -/
theorem verify_ok_iff_path (transcript : SigmaTranscript) (H : RistrettoPoint)
    (proof : ZeroCiphertextProof) (P C D : RistrettoPoint) (state : transcript.State) :
    (proof.verifyDirect transcript H P C D state).1 = .ok () ↔
      P.isIdentity = false ∧ C.isIdentity = false ∧ D.isIdentity = false ∧
      Sigma.isIdentityEncoding proof.Y_P = false ∧
      ∃ Y_P Y_D,
        RistrettoPoint.decompress proof.Y_P = some Y_P ∧
        RistrettoPoint.decompress proof.Y_D = some Y_D ∧
        (check proof H P C D Y_P Y_D
          (challenges transcript proof P C D state).1
          (challenges transcript proof P C D state).2.1).isIdentity = true := by
  cases publicP : P.isIdentity <;> cases publicC : C.isIdentity <;>
    cases publicD : D.isIdentity <;> cases announcement : Sigma.isIdentityEncoding proof.Y_P <;>
    simp [verifyDirect, challenges, check, publicP, publicC, publicD, announcement]
  cases decodedP : RistrettoPoint.decompress proof.Y_P with
  | none => simp
  | some Y_P =>
    cases decodedD : RistrettoPoint.decompress proof.Y_D with
    | none => simp
    | some Y_D =>
      simp only [Option.some.injEq]
      split <;> simp_all

end ZeroCiphertextProof

end Solanalib.Specs.SolanaZkSdk
