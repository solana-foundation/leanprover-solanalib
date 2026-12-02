module

public import Solanalib.Specs.SolanaZkSdk.PubkeyValidity
public import Solanalib.Specs.Curve25519Dalek.Ristretto

@[expose] public section

/-!
# Public-key verifier with direct Dalek operations

This instantiates the point operations of the verifier with the concrete serial implementation.
The transcript transitions and already constructed Pedersen generator remain inputs. Point A
uses the challenge actually returned by these transitions and needs no hash assumption.
-/

namespace Solanalib.Specs.SolanaZkSdk

/-- The stateful transcript operations called by the source verifier. -/
structure PubkeyTranscript where
  State : Type
  appendMessage : State → List UInt8 → List UInt8 → State
  challengeBytes : State → List UInt8 → Vector UInt8 64 × State

/-- Concrete serial Dalek backend; all point and scalar calculations are pure Lean code. -/
def PubkeyVerifierBackend.direct (transcript : PubkeyTranscript)
    (H : Curve25519Dalek.RistrettoPoint) : PubkeyVerifierBackend where
  Point := Curve25519Dalek.RistrettoPoint
  Transcript := transcript.State
  compress := Curve25519Dalek.RistrettoPoint.compress
  isIdentity := Curve25519Dalek.RistrettoPoint.isIdentity
  decompress := Curve25519Dalek.RistrettoPoint.decompress
  vartimeMultiscalarMul := Curve25519Dalek.RistrettoPoint.vartimeMultiscalarMul
  H := H
  appendMessage := transcript.appendMessage
  challengeBytes := transcript.challengeBytes

/-- The source verifier with concrete point decoding, compression, identity and Straus calls. -/
def PubkeyValidityProof.verifyDirect (transcript : PubkeyTranscript)
    (H : Curve25519Dalek.RistrettoPoint) (proof : PubkeyValidityProof)
    (pubkey : Curve25519Dalek.RistrettoPoint) (state : transcript.State) :
    Except PubkeyValidityProofVerificationError Unit × transcript.State :=
  proof.verify (PubkeyVerifierBackend.direct transcript H) pubkey state

end Solanalib.Specs.SolanaZkSdk
