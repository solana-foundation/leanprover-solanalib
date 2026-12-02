module

public import Solanalib.Specs.SolanaZkSdk.SigmaCommon
public import Solanalib.Specs.Curve25519Dalek.RistrettoMsm

@[expose] public section

/-!
# Direct ciphertext–commitment equality verifier

This functional port follows `ciphertext_commitment_equality.rs::verify` and the
transcript helpers at zk-sdk revision `509d67bb656a61f1be121a66afebb4338401ffb0`.
It retains every early-return state, compressed-byte guard, scalar operation and the
eleven-term source multiscalar order. The transcript transitions and constructed
Pedersen generators remain explicit inputs.
-/

namespace Solanalib.Specs.SolanaZkSdk

open Curve25519Dalek

/-- The three compressed announcements and canonical source response representations. -/
structure CiphertextCommitmentEqualityProof where
  Y0 : Vector UInt8 32
  Y1 : Vector UInt8 32
  Y2 : Vector UInt8 32
  zs : Scalar.Value
  zx : Scalar.Value
  zr : Scalar.Value
  deriving DecidableEq, Repr

namespace CiphertextCommitmentEqualityProof

/-- The points returned by the source public-key, ciphertext and commitment accessors. -/
structure Input where
  pubkey : RistrettoPoint
  ciphertextCommitment : RistrettoPoint
  handle : RistrettoPoint
  commitment : RistrettoPoint
  deriving DecidableEq, Repr

/-- The source short-circuit public-input identity check, in evaluation order. -/
def publicIdentity (input : Input) : Bool :=
  input.pubkey.isIdentity || input.ciphertextCommitment.isIdentity ||
    input.handle.isIdentity || input.commitment.isIdentity

/-- Context bytes and protocol domain separator, reached after the public guards. -/
def prepare (transcript : SigmaTranscript) (input : Input)
    (state : transcript.State) : transcript.State :=
  let state := Sigma.appendPoint transcript state "pubkey" input.pubkey
  let state := Sigma.appendMessage transcript state "ciphertext"
    (input.ciphertextCommitment.compress.toList ++ input.handle.compress.toList)
  let state := Sigma.appendPoint transcript state "commitment" input.commitment
  Sigma.domainSep transcript state "ciphertext-commitment-equality-proof"

/-- The challenge phase after announcement validation; response appends precede `w`. -/
def challenges (transcript : SigmaTranscript) (proof : CiphertextCommitmentEqualityProof)
    (state : transcript.State) : Scalar.Value × Scalar.Value × transcript.State :=
  let (c, state) := Sigma.challengeScalar transcript state "c"
  let state := Sigma.appendScalar transcript state "z_s" proof.zs
  let state := Sigma.appendScalar transcript state "z_x" proof.zx
  let state := Sigma.appendScalar transcript state "z_r" proof.zr
  let (w, state) := Sigma.challengeScalar transcript state "w"
  (c, w, state)

/-- Total transcript prefix used to name challenges even when a preceding guard rejects.
On accepting paths these are precisely the challenges drawn by `verifyDirect`. -/
def trace (transcript : SigmaTranscript) (proof : CiphertextCommitmentEqualityProof)
    (input : Input) (state : transcript.State) :
    Scalar.Value × Scalar.Value × transcript.State :=
  let state := prepare transcript input state
  let state := Sigma.appendCompressed transcript state "Y_0" proof.Y0
  let state := Sigma.appendCompressed transcript state "Y_1" proof.Y1
  let state := Sigma.appendCompressed transcript state "Y_2" proof.Y2
  challenges transcript proof state

/-- Powers and negations are computed before decoding, in the source order. -/
def foldingValues (w : Scalar.Value) : Scalar.Value × Scalar.Value × Scalar.Value :=
  let ww := Scalar.mul w w
  let nw := Scalar.neg w
  let nww := Scalar.neg ww
  (ww, nw, nww)

/-- The source scalar vector, using the already computed powers and negations. -/
def msmScalarsWith (proof : CiphertextCommitmentEqualityProof) (c w : Scalar.Value)
    (values : Scalar.Value × Scalar.Value × Scalar.Value) : Vector Scalar.Value 11 :=
  let ww := values.1
  let nw := values.2.1
  let nww := values.2.2
  #v[proof.zs, Scalar.neg c, Scalar.neg Scalar.ONE,
    Scalar.mul w proof.zx, Scalar.mul w proof.zs, Scalar.mul nw c, nw,
    Scalar.mul ww proof.zx, Scalar.mul ww proof.zr, Scalar.mul nww c, nww]

/-- The complete source scalar vector, for its mathematical interpretation. -/
def msmScalars (proof : CiphertextCommitmentEqualityProof) (c w : Scalar.Value) :
    Vector Scalar.Value 11 :=
  msmScalarsWith proof c w (foldingValues w)

/-- Point order paired with the eleven scalar terms. -/
def msmPoints (generators : SigmaGenerators) (input : Input) (Y0 Y1 Y2 : RistrettoPoint) :
    Vector RistrettoPoint 11 :=
  #v[input.pubkey, generators.H, Y0, generators.G, input.handle,
    input.ciphertextCommitment, Y1, generators.G, generators.H, input.commitment, Y2]

/-- The actual source call, using powers computed before the announcement decodes. -/
def checkWith (generators : SigmaGenerators) (proof : CiphertextCommitmentEqualityProof)
    (input : Input) (Y0 Y1 Y2 : RistrettoPoint) (c w : Scalar.Value)
    (values : Scalar.Value × Scalar.Value × Scalar.Value) : RistrettoPoint :=
  RistrettoPoint.vartimeMultiscalarMulN (msmScalarsWith proof c w values)
    (msmPoints generators input Y0 Y1 Y2)

/-- The complete direct check, for its mathematical interpretation. -/
def check (generators : SigmaGenerators) (proof : CiphertextCommitmentEqualityProof)
    (input : Input) (Y0 Y1 Y2 : RistrettoPoint) (c w : Scalar.Value) : RistrettoPoint :=
  checkWith generators proof input Y0 Y1 Y2 c w (foldingValues w)

/-- Decode in source order and perform the direct eleven-term multiscalar identity test. -/
def finish (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCommitmentEqualityProof) (input : Input)
    (values : Scalar.Value × Scalar.Value × transcript.State) :
    Except EqualityProofVerificationError Unit × transcript.State :=
  let powers := foldingValues values.2.1
  match RistrettoPoint.decompress proof.Y0 with
  | none => (.error ⟨.Deserialization⟩, values.2.2)
  | some Y0 =>
    match RistrettoPoint.decompress proof.Y1 with
    | none => (.error ⟨.Deserialization⟩, values.2.2)
    | some Y1 =>
      match RistrettoPoint.decompress proof.Y2 with
      | none => (.error ⟨.Deserialization⟩, values.2.2)
      | some Y2 =>
        if (checkWith generators proof input Y0 Y1 Y2 values.1 values.2.1 powers).isIdentity then
          (.ok (), values.2.2)
        else (.error ⟨.AlgebraicRelation⟩, values.2.2)

/-- The source verifier with concrete Dalek operations and explicit state on every return. -/
def verifyDirect (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCommitmentEqualityProof) (input : Input) (state : transcript.State) :
    Except EqualityProofVerificationError Unit × transcript.State :=
  if publicIdentity input then (.error ⟨.IdentityPoint⟩, state)
  else
    let state := prepare transcript input state
    if Sigma.isIdentityEncoding proof.Y0 then
      (.error ⟨.Transcript .ValidationError⟩, state)
    else
      let state := Sigma.appendCompressed transcript state "Y_0" proof.Y0
      if Sigma.isIdentityEncoding proof.Y1 then
        (.error ⟨.Transcript .ValidationError⟩, state)
      else
        let state := Sigma.appendCompressed transcript state "Y_1" proof.Y1
        if Sigma.isIdentityEncoding proof.Y2 then
          (.error ⟨.Transcript .ValidationError⟩, state)
        else
          let state := Sigma.appendCompressed transcript state "Y_2" proof.Y2
          finish transcript generators proof input (challenges transcript proof state)

/-- Exactly the identity checks implemented by the source, separated from representation facts. -/
def Guards (proof : CiphertextCommitmentEqualityProof) (input : Input) : Prop :=
  publicIdentity input = false ∧ Sigma.isIdentityEncoding proof.Y0 = false ∧
    Sigma.isIdentityEncoding proof.Y1 = false ∧ Sigma.isIdentityEncoding proof.Y2 = false

/-- The public identity branch returns before any transcript change. -/
theorem verify_reject_public (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCommitmentEqualityProof) (input : Input) (state : transcript.State)
    (identity : publicIdentity input = true) :
    verifyDirect transcript generators proof input state = (.error ⟨.IdentityPoint⟩, state) := by
  simp only [verifyDirect, identity, ↓reduceIte]

/-- The final stage accepts exactly when all source decodes and the direct MSM test succeed. -/
theorem finish_ok_iff (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCommitmentEqualityProof) (input : Input)
    (values : Scalar.Value × Scalar.Value × transcript.State) :
    (finish transcript generators proof input values).1 = .ok () ↔
      ∃ Y0 Y1 Y2,
        RistrettoPoint.decompress proof.Y0 = some Y0 ∧
        RistrettoPoint.decompress proof.Y1 = some Y1 ∧
        RistrettoPoint.decompress proof.Y2 = some Y2 ∧
        (check generators proof input Y0 Y1 Y2 values.1 values.2.1).isIdentity = true := by
  cases h0 : RistrettoPoint.decompress proof.Y0 <;>
    cases h1 : RistrettoPoint.decompress proof.Y1 <;>
    cases h2 : RistrettoPoint.decompress proof.Y2 <;> simp_all [finish]
  split <;> simp_all [check]

/-- Acceptance derives every guard and all three successful decodes, with no validity premise. -/
theorem verify_ok_iff (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCommitmentEqualityProof) (input : Input) (state : transcript.State) :
    (verifyDirect transcript generators proof input state).1 = .ok () ↔
      Guards proof input ∧
      ∃ Y0 Y1 Y2,
        RistrettoPoint.decompress proof.Y0 = some Y0 ∧
        RistrettoPoint.decompress proof.Y1 = some Y1 ∧
        RistrettoPoint.decompress proof.Y2 = some Y2 ∧
        RistrettoPoint.isIdentity (check generators proof input Y0 Y1 Y2
          (trace transcript proof input state).1 (trace transcript proof input state).2.1) =
          true := by
  cases hp : publicIdentity input <;>
    cases h0 : Sigma.isIdentityEncoding proof.Y0 <;>
    cases h1 : Sigma.isIdentityEncoding proof.Y1 <;>
    cases h2 : Sigma.isIdentityEncoding proof.Y2 <;>
    simp only [verifyDirect, Guards, hp, h0, h1, h2, Bool.false_eq_true, ↓reduceIte,
      Bool.true_eq_false, false_and, and_false, true_and, reduceCtorEq] <;>
    simpa only [trace] using finish_ok_iff transcript generators proof input
      (trace transcript proof input state)

/-- **C:** any checked public identity or compressed announcement identity forces rejection.
No condition is imposed on any of the other inputs. -/
theorem verify_reject_of_guard (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCommitmentEqualityProof) (input : Input) (state : transcript.State)
    (identity : input.pubkey.isIdentity = true ∨
      input.ciphertextCommitment.isIdentity = true ∨ input.handle.isIdentity = true ∨
      input.commitment.isIdentity = true ∨ Sigma.isIdentityEncoding proof.Y0 = true ∨
      Sigma.isIdentityEncoding proof.Y1 = true ∨ Sigma.isIdentityEncoding proof.Y2 = true) :
    (verifyDirect transcript generators proof input state).1 ≠ .ok () := by
  intro accepted
  obtain ⟨guards, _⟩ := (verify_ok_iff transcript generators proof input state).mp accepted
  rcases guards with ⟨hp, h0, h1, h2⟩
  simp only [publicIdentity, Bool.or_eq_false_iff] at hp
  rcases hp with ⟨⟨⟨hp, hc⟩, hd⟩, hm⟩
  rcases identity with h | h | h | h | h | h | h <;> simp_all

end CiphertextCommitmentEqualityProof

end Solanalib.Specs.SolanaZkSdk
