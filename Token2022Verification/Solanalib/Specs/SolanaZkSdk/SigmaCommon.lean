module

public import Solanalib.Specs.SolanaZkSdk.PubkeyValidityDirect

@[expose] public section

/-!
# Shared sigma-proof transcript operations

These helpers follow `zk-sdk/src/transcript.rs` at revision
`509d67bb656a61f1be121a66afebb4338401ffb0`. The transcript state transitions remain
explicit inputs. Scalar challenge reduction and compressed-identity validation use the
direct source operations. Validation compares bytes and does not decompress the point.
-/

namespace Solanalib.Specs.SolanaZkSdk

/-- The same transcript interface used by the public-key verifier. -/
abbrev SigmaTranscript := PubkeyTranscript

/-- The source shared error newtype for grouped and batched validity proofs. -/
structure ValidityProofVerificationError where
  cause : SigmaProofVerificationError
  deriving DecidableEq, Repr

/-- The source shared error newtype for both ciphertext equality proofs. -/
structure EqualityProofVerificationError where
  cause : SigmaProofVerificationError
  deriving DecidableEq, Repr

/-- Already constructed source Pedersen generators. -/
structure SigmaGenerators where
  G : Curve25519Dalek.RistrettoPoint
  H : Curve25519Dalek.RistrettoPoint

namespace Sigma

/-- The canonical compressed identity. -/
def compressedIdentity : Vector UInt8 32 := Vector.replicate 32 0

/-- Literal message labels are encoded as UTF-8, as in the ASCII Rust byte strings. -/
def appendMessage (transcript : SigmaTranscript) (state : transcript.State)
    (label : String) (message : List UInt8) : transcript.State :=
  transcript.appendMessage state label.toUTF8.toList message

/-- `TranscriptProtocol::append_point`, with an already compressed point. -/
def appendCompressed (transcript : SigmaTranscript) (state : transcript.State)
    (label : String) (bytes : Vector UInt8 32) : transcript.State :=
  appendMessage transcript state label bytes.toList

/-- Compress a raw point before appending its source bytes. -/
def appendPoint (transcript : SigmaTranscript) (state : transcript.State)
    (label : String) (point : Curve25519Dalek.RistrettoPoint) : transcript.State :=
  appendCompressed transcript state label point.compress

/-- `TranscriptProtocol::append_scalar` observes all stored scalar bytes. -/
def appendScalar (transcript : SigmaTranscript) (state : transcript.State)
    (label : String) (scalar : Curve25519Dalek.Scalar.Value) : transcript.State :=
  appendMessage transcript state label scalar.bytes.toList

/-- The eight little-endian bytes used by `Transcript::append_u64`. -/
def u64Bytes (value : UInt64) : List UInt8 :=
  List.ofFn fun i : Fin 8 => UInt8.ofNat (value.toNat / 2^(8 * i.val))

/-- Append the complete little-endian representation of a source `u64`. -/
def appendU64 (transcript : SigmaTranscript) (state : transcript.State)
    (label : String) (value : UInt64) : transcript.State :=
  appendMessage transcript state label (u64Bytes value)

/-- The common `dom-sep` transcript message. -/
def domainSep (transcript : SigmaTranscript) (state : transcript.State)
    (tag : String) : transcript.State :=
  appendMessage transcript state "dom-sep" tag.toUTF8.toList

/-- Draw all 64 source challenge bytes, then perform the direct Dalek wide reduction. -/
def challengeScalar (transcript : SigmaTranscript) (state : transcript.State)
    (label : String) : Curve25519Dalek.Scalar.Value × transcript.State :=
  let (bytes, state) := transcript.challengeBytes state label.toUTF8.toList
  (Curve25519Dalek.Scalar.from_bytes_mod_order_wide bytes, state)

/-- The source compressed identity test. Arbitrary nonzero encodings may still fail decoding. -/
def isIdentityEncoding (bytes : Vector UInt8 32) : Bool :=
  decide (bytes.toList = compressedIdentity.toList)

/-- Reject before appending the identity encoding, retaining the state on both paths. -/
def validateAndAppendPoint (transcript : SigmaTranscript) (state : transcript.State)
    (label : String) (bytes : Vector UInt8 32) :
    Except TranscriptError Unit × transcript.State :=
  if isIdentityEncoding bytes then
    (.error .ValidationError, state)
  else
    (.ok (), appendCompressed transcript state label bytes)

end Sigma

end Solanalib.Specs.SolanaZkSdk
