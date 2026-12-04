module

public import Solanalib.Specs.Curve25519Dalek.Scalar

@[expose] public section

/-!
# Functional public-key validity verifier

The check order, transcript calls, scalar calculations and three-term MSM follow
`solana-zk-sdk` 8.0.1 at revision `509d67bb656a61f1be121a66afebb4338401ffb0`.
Dalek scalar arithmetic is concrete. This interface takes explicit point, generator and
transcript providers. `PubkeyValidityDirect` instantiates the point operations with the direct
serial Dalek code. The separate mathematical layer proves A–D for valid representations,
including the exact honest acceptance conditions and zero-nonce rejection. Merlin and
generator construction remain explicit inputs.
See `source-notes/functional-zk-verifiers.md` for source pins and open obligations.
-/

namespace Solanalib.Specs.SolanaZkSdk

/-- The error exposed by `TranscriptProtocol::validate_and_append_point`. -/
inductive TranscriptError where
  | ValidationError
  deriving DecidableEq, Repr

/-- `sigma_proofs::errors::SigmaProofVerificationError`, in source constructor order. -/
inductive SigmaProofVerificationError where
  | AlgebraicRelation
  | Deserialization
  | MultiscalarMul
  | Transcript (error : TranscriptError)
  | IdentityPoint
  deriving DecidableEq, Repr

/-- The source newtype around the shared sigma verifier error. -/
structure PubkeyValidityProofVerificationError where
  /-- The wrapped cause. -/
  cause : SigmaProofVerificationError
  deriving DecidableEq, Repr

/-- `PubkeyValidityProof`: compressed commitment and the stored scalar response. -/
structure PubkeyValidityProof where
  /-- The 32-byte compressed point. Construction does not assume successful decompression. -/
  Y : Vector UInt8 32
  /-- The source scalar representation. -/
  z : Curve25519Dalek.Scalar.Value
  deriving DecidableEq, Repr

/-- Pure interfaces for the point and transcript dependencies of the verifier.
They compute values, rather than supplying an assumed verification result. The MSM interface
is restricted to the three terms used by this verifier. Resource failures and Rust panics
are outside this return-only slice; source bindings must account for them separately. -/
structure PubkeyVerifierBackend where
  /-- The representation chosen for decompressed Ristretto points. -/
  Point : Type
  /-- The complete Merlin state, including state observable through later challenges. -/
  Transcript : Type
  /-- `RistrettoPoint::compress`, used by `ElGamalPubkey::to_bytes`. -/
  compress : Point → Vector UInt8 32
  /-- The source `IsIdentity` check on a decompressed point. -/
  isIdentity : Point → Bool
  /-- `CompressedRistretto::decompress`, including decoding failure. -/
  decompress : Vector UInt8 32 → Option Point
  /-- The source three-term variable-time MSM, instantiated by `PubkeyValidityDirect`. -/
  vartimeMultiscalarMul : Vector Curve25519Dalek.Scalar.Value 3 → Vector Point 3 → Point
  /-- The source Pedersen generator `H`. Its hash-to-group definition is not discharged here. -/
  H : Point
  /-- `merlin::Transcript::append_message`, expressed as a state transition. -/
  appendMessage : Transcript → List UInt8 → List UInt8 → Transcript
  /-- The 64 bytes and updated state produced by `merlin::Transcript::challenge_bytes`. -/
  challengeBytes : Transcript → List UInt8 → Vector UInt8 64 × Transcript

namespace PubkeyValidityProof

/-- The source byte-string literal `b"pubkey"`. -/
def pubkeyLabel : List UInt8 := [112, 117, 98, 107, 101, 121]

/-- The source byte-string literal `b"dom-sep"`. -/
def domainLabel : List UInt8 := [100, 111, 109, 45, 115, 101, 112]

/-- The source byte-string literal `b"pubkey-proof"`. -/
def pubkeyDomain : List UInt8 := [112, 117, 98, 107, 101, 121, 45, 112, 114, 111, 111, 102]

/-- The compressed Ristretto identity used by `validate_and_append_point`. -/
def compressedIdentity : Vector UInt8 32 := Vector.replicate 32 0

/-- Hash the public key and append the domain separator, before testing its identity. -/
def prepare (backend : PubkeyVerifierBackend) (pubkey : backend.Point)
    (transcript : backend.Transcript) : backend.Transcript :=
  let transcript := backend.appendMessage transcript pubkeyLabel
    (backend.compress pubkey).toList
  backend.appendMessage transcript domainLabel pubkeyDomain

/-- Append `Y` and draw `c`; this helper is called only after both identity checks. -/
def challenge (backend : PubkeyVerifierBackend) (proof : PubkeyValidityProof)
    (transcript : backend.Transcript) : Curve25519Dalek.Scalar.Value × backend.Transcript :=
  let transcript := backend.appendMessage transcript [89] proof.Y.toList
  let (bytes, transcript) := backend.challengeBytes transcript [99]
  (Curve25519Dalek.Scalar.from_bytes_mod_order_wide bytes, transcript)

/-- `PubkeyValidityProof::verify`, with explicit state on both success and failure.
The final test remains the single source MSM with scalars `[z, -c, -1]`. -/
def verify (backend : PubkeyVerifierBackend) (proof : PubkeyValidityProof)
    (pubkey : backend.Point) (transcript : backend.Transcript) :
    Except PubkeyValidityProofVerificationError Unit × backend.Transcript :=
  let transcript := prepare backend pubkey transcript
  if backend.isIdentity pubkey then
    (.error ⟨.IdentityPoint⟩, transcript)
  else if proof.Y.toList = compressedIdentity.toList then
    (.error ⟨.Transcript .ValidationError⟩, transcript)
  else
    let (c, transcript) := challenge backend proof transcript
    match backend.decompress proof.Y with
    | none => (.error ⟨.Deserialization⟩, transcript)
    | some Y =>
      let check := backend.vartimeMultiscalarMul
        #v[proof.z, Curve25519Dalek.Scalar.neg c,
          Curve25519Dalek.Scalar.neg Curve25519Dalek.Scalar.ONE]
        #v[backend.H, pubkey, Y]
      if backend.isIdentity check then (.ok (), transcript)
      else (.error ⟨.AlgebraicRelation⟩, transcript)

/-- The identity public-key guard rejects, retaining both preceding transcript appends.
This is the control-flow identity-rejection statement for the functional verifier. -/
theorem verify_reject_of_identity (backend : PubkeyVerifierBackend)
    (proof : PubkeyValidityProof) (pubkey : backend.Point) (transcript : backend.Transcript)
    (identity : backend.isIdentity pubkey = true) :
    verify backend proof pubkey transcript =
      (.error ⟨.IdentityPoint⟩, prepare backend pubkey transcript) := by
  simp only [verify, identity, ↓reduceIte]

/-- The compressed identity is rejected before `Y` absorption and challenge generation. -/
theorem verify_reject_of_compressed_identity (backend : PubkeyVerifierBackend)
    (proof : PubkeyValidityProof) (pubkey : backend.Point) (transcript : backend.Transcript)
    (nonidentity : backend.isIdentity pubkey = false) (identity : proof.Y = compressedIdentity) :
    verify backend proof pubkey transcript =
      (.error ⟨.Transcript .ValidationError⟩, prepare backend pubkey transcript) := by
  simp only [verify, nonidentity, Bool.false_eq_true, ↓reduceIte, identity]

/-- Decoding failure retains the state after drawing the challenge, as in Rust. -/
theorem verify_reject_of_decompression (backend : PubkeyVerifierBackend)
    (proof : PubkeyValidityProof) (pubkey : backend.Point) (transcript : backend.Transcript)
    (nonidentity : backend.isIdentity pubkey = false)
    (nonzeroEncoding : proof.Y ≠ compressedIdentity) (invalid : backend.decompress proof.Y = none) :
    verify backend proof pubkey transcript =
      (.error ⟨.Deserialization⟩,
        (challenge backend proof (prepare backend pubkey transcript)).2) := by
  simp only [verify, nonidentity, Bool.false_eq_true, ↓reduceIte, Vector.toList_inj,
    nonzeroEncoding, invalid]

/-- Once guards and decoding pass, acceptance is exactly the source MSM identity test.
Turning this into the documented group equation requires point and MSM interpretation lemmas. -/
theorem verify_ok_iff_msm_identity (backend : PubkeyVerifierBackend)
    (proof : PubkeyValidityProof) (pubkey Y : backend.Point) (transcript : backend.Transcript)
    (nonidentity : backend.isIdentity pubkey = false)
    (nonzeroEncoding : proof.Y ≠ compressedIdentity)
    (decoded : backend.decompress proof.Y = some Y) :
    (verify backend proof pubkey transcript).1 = .ok () ↔
      backend.isIdentity (backend.vartimeMultiscalarMul
        #v[proof.z, Curve25519Dalek.Scalar.neg
          (challenge backend proof (prepare backend pubkey transcript)).1,
          Curve25519Dalek.Scalar.neg Curve25519Dalek.Scalar.ONE]
        #v[backend.H, pubkey, Y]) = true := by
  simp only [verify, nonidentity, Bool.false_eq_true, ↓reduceIte, Vector.toList_inj,
    nonzeroEncoding, decoded]
  split <;> simp_all

end PubkeyValidityProof

end Solanalib.Specs.SolanaZkSdk
