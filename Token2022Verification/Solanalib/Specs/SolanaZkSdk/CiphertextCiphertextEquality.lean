module

public import Solanalib.Specs.SolanaZkSdk.SigmaCommon
public import Solanalib.Specs.Curve25519Dalek.RistrettoMsm

@[expose] public section

/-!
# Direct ciphertext–ciphertext equality verifier

This port follows `ciphertext_ciphertext_equality.rs::verify` at zk-sdk revision
`509d67bb656a61f1be121a66afebb4338401ffb0`. It retains the source guard order,
transcript updates on every return, scalar operation order and fourteen-term direct
Dalek multiscalar multiplication. The second ciphertext may be the identity.
-/

namespace Solanalib.Specs.SolanaZkSdk

open Curve25519Dalek

/-- The four compressed announcements and three stored scalar responses. -/
structure CiphertextCiphertextEqualityProof where
  Y0 : Vector UInt8 32
  Y1 : Vector UInt8 32
  Y2 : Vector UInt8 32
  Y3 : Vector UInt8 32
  zs : Scalar.Value
  zx : Scalar.Value
  zr : Scalar.Value
  deriving DecidableEq, Repr

namespace CiphertextCiphertextEqualityProof

/-- The points returned by the source public-key and ciphertext accessors. -/
structure Input where
  firstPubkey : RistrettoPoint
  secondPubkey : RistrettoPoint
  firstCommitment : RistrettoPoint
  firstHandle : RistrettoPoint
  secondCommitment : RistrettoPoint
  secondHandle : RistrettoPoint
  deriving DecidableEq, Repr

/-- The source short-circuit guard omits both points of the second ciphertext. -/
def publicIdentity (input : Input) : Bool :=
  input.firstPubkey.isIdentity || input.secondPubkey.isIdentity ||
    input.firstCommitment.isIdentity || input.firstHandle.isIdentity

/-- The exact context bytes followed by the protocol domain separator. -/
def prepare (transcript : SigmaTranscript) (input : Input)
    (state : transcript.State) : transcript.State :=
  let state := Sigma.appendPoint transcript state "first-pubkey" input.firstPubkey
  let state := Sigma.appendPoint transcript state "second-pubkey" input.secondPubkey
  let state := Sigma.appendMessage transcript state "first-ciphertext"
    (input.firstCommitment.compress.toList ++ input.firstHandle.compress.toList)
  let state := Sigma.appendMessage transcript state "second-ciphertext"
    (input.secondCommitment.compress.toList ++ input.secondHandle.compress.toList)
  Sigma.domainSep transcript state "ciphertext-ciphertext-equality-proof"

/-- Draw `c`, append all three responses, then draw the folding weight `w`. -/
def challenges (transcript : SigmaTranscript) (proof : CiphertextCiphertextEqualityProof)
    (state : transcript.State) : Scalar.Value × Scalar.Value × transcript.State :=
  let (c, state) := Sigma.challengeScalar transcript state "c"
  let state := Sigma.appendScalar transcript state "z_s" proof.zs
  let state := Sigma.appendScalar transcript state "z_x" proof.zx
  let state := Sigma.appendScalar transcript state "z_r" proof.zr
  let (w, state) := Sigma.challengeScalar transcript state "w"
  (c, w, state)

/-- Total transcript prefix naming the honest prover challenges even on rejected inputs.
On accepting paths this is exactly the challenge trace of `verifyDirect`. -/
def trace (transcript : SigmaTranscript) (proof : CiphertextCiphertextEqualityProof)
    (input : Input) (state : transcript.State) :
    Scalar.Value × Scalar.Value × transcript.State :=
  let state := prepare transcript input state
  let state := Sigma.appendCompressed transcript state "Y_0" proof.Y0
  let state := Sigma.appendCompressed transcript state "Y_1" proof.Y1
  let state := Sigma.appendCompressed transcript state "Y_2" proof.Y2
  let state := Sigma.appendCompressed transcript state "Y_3" proof.Y3
  challenges transcript proof state

/-- The source intermediates computed immediately after drawing the folding challenge. -/
structure FoldingPowers where
  ww : Scalar.Value
  www : Scalar.Value
  nw : Scalar.Value
  nww : Scalar.Value
  nwww : Scalar.Value

/-- Compute the two powers and three negations before any announcement decompression. -/
def foldingPowers (w : Scalar.Value) : FoldingPowers :=
  let ww := Scalar.mul w w
  let www := Scalar.mul w ww
  let nw := Scalar.neg w
  let nww := Scalar.neg ww
  let nwww := Scalar.neg www
  ⟨ww, www, nw, nww, nwww⟩

/-- The source coefficient vector is constructed after decompression from the saved powers. -/
def msmScalarsWithPowers (proof : CiphertextCiphertextEqualityProof) (c w : Scalar.Value)
    (powers : FoldingPowers) : Vector Scalar.Value 14 :=
  #v[proof.zs, Scalar.neg c, Scalar.neg Scalar.ONE,
    Scalar.mul w proof.zx, Scalar.mul w proof.zs, Scalar.mul powers.nw c, powers.nw,
    Scalar.mul powers.ww proof.zx, Scalar.mul powers.ww proof.zr,
    Scalar.mul powers.nww c, powers.nww,
    Scalar.mul powers.www proof.zr, Scalar.mul powers.nwww c, powers.nwww]

/-- The fourteen coefficients as a total helper, retaining source arithmetic order. -/
def msmScalars (proof : CiphertextCiphertextEqualityProof) (c w : Scalar.Value) :
    Vector Scalar.Value 14 :=
  msmScalarsWithPowers proof c w (foldingPowers w)

/-- The source point order paired with the fourteen coefficients. -/
def msmPoints (generators : SigmaGenerators) (input : Input)
    (Y0 Y1 Y2 Y3 : RistrettoPoint) : Vector RistrettoPoint 14 :=
  #v[input.firstPubkey, generators.H, Y0, generators.G, input.firstHandle,
    input.firstCommitment, Y1, generators.G, generators.H, input.secondCommitment, Y2,
    input.secondPubkey, input.secondHandle, Y3]

/-- The direct Straus call, using the intermediates already computed before decoding. -/
def checkWithPowers (generators : SigmaGenerators) (proof : CiphertextCiphertextEqualityProof)
    (input : Input) (Y0 Y1 Y2 Y3 : RistrettoPoint) (c w : Scalar.Value)
    (powers : FoldingPowers) : RistrettoPoint :=
  RistrettoPoint.vartimeMultiscalarMulN (msmScalarsWithPowers proof c w powers)
    (msmPoints generators input Y0 Y1 Y2 Y3)

/-- A total name for the concrete source check at the given challenges. -/
def check (generators : SigmaGenerators) (proof : CiphertextCiphertextEqualityProof)
    (input : Input) (Y0 Y1 Y2 Y3 : RistrettoPoint) (c w : Scalar.Value) : RistrettoPoint :=
  checkWithPowers generators proof input Y0 Y1 Y2 Y3 c w (foldingPowers w)

/-- Decode in source order and perform the direct multiscalar identity test. -/
def finish (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCiphertextEqualityProof) (input : Input)
    (values : Scalar.Value × Scalar.Value × transcript.State) :
    Except EqualityProofVerificationError Unit × transcript.State :=
  let powers := foldingPowers values.2.1
  match RistrettoPoint.decompress proof.Y0 with
  | none => (.error ⟨.Deserialization⟩, values.2.2)
  | some Y0 =>
    match RistrettoPoint.decompress proof.Y1 with
    | none => (.error ⟨.Deserialization⟩, values.2.2)
    | some Y1 =>
      match RistrettoPoint.decompress proof.Y2 with
      | none => (.error ⟨.Deserialization⟩, values.2.2)
      | some Y2 =>
        match RistrettoPoint.decompress proof.Y3 with
        | none => (.error ⟨.Deserialization⟩, values.2.2)
        | some Y3 =>
          if (checkWithPowers generators proof input Y0 Y1 Y2 Y3
              values.1 values.2.1 powers).isIdentity then
            (.ok (), values.2.2)
          else (.error ⟨.AlgebraicRelation⟩, values.2.2)

/-- The source verifier with concrete Dalek operations and explicit state on every return. -/
def verifyDirect (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCiphertextEqualityProof) (input : Input) (state : transcript.State) :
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
          if Sigma.isIdentityEncoding proof.Y3 then
            (.error ⟨.Transcript .ValidationError⟩, state)
          else
            let state := Sigma.appendCompressed transcript state "Y_3" proof.Y3
            finish transcript generators proof input (challenges transcript proof state)

/-- Precisely the source identity checks, separated from representation obligations. -/
def Guards (proof : CiphertextCiphertextEqualityProof) (input : Input) : Prop :=
  publicIdentity input = false ∧ Sigma.isIdentityEncoding proof.Y0 = false ∧
    Sigma.isIdentityEncoding proof.Y1 = false ∧ Sigma.isIdentityEncoding proof.Y2 = false ∧
    Sigma.isIdentityEncoding proof.Y3 = false

/-- Public identity rejection returns without changing the transcript. -/
theorem verify_reject_public (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCiphertextEqualityProof) (input : Input) (state : transcript.State)
    (identity : publicIdentity input = true) :
    verifyDirect transcript generators proof input state = (.error ⟨.IdentityPoint⟩, state) := by
  simp only [verifyDirect, identity, ↓reduceIte]

/-- The final stage accepts exactly when every decode and the direct MSM test succeed. -/
theorem finish_ok_iff (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCiphertextEqualityProof) (input : Input)
    (values : Scalar.Value × Scalar.Value × transcript.State) :
    (finish transcript generators proof input values).1 = .ok () ↔
      ∃ Y0 Y1 Y2 Y3,
        RistrettoPoint.decompress proof.Y0 = some Y0 ∧
        RistrettoPoint.decompress proof.Y1 = some Y1 ∧
        RistrettoPoint.decompress proof.Y2 = some Y2 ∧
        RistrettoPoint.decompress proof.Y3 = some Y3 ∧
        (check generators proof input Y0 Y1 Y2 Y3 values.1 values.2.1).isIdentity = true := by
  cases h0 : RistrettoPoint.decompress proof.Y0 <;>
    cases h1 : RistrettoPoint.decompress proof.Y1 <;>
    cases h2 : RistrettoPoint.decompress proof.Y2 <;>
    cases h3 : RistrettoPoint.decompress proof.Y3 <;> simp_all [finish]
  split <;> simp_all [check]

/-- Acceptance derives every guard and successful decode, without validity assumptions. -/
theorem verify_ok_iff (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCiphertextEqualityProof) (input : Input) (state : transcript.State) :
    (verifyDirect transcript generators proof input state).1 = .ok () ↔
      Guards proof input ∧
      ∃ Y0 Y1 Y2 Y3,
        RistrettoPoint.decompress proof.Y0 = some Y0 ∧
        RistrettoPoint.decompress proof.Y1 = some Y1 ∧
        RistrettoPoint.decompress proof.Y2 = some Y2 ∧
        RistrettoPoint.decompress proof.Y3 = some Y3 ∧
        RistrettoPoint.isIdentity (check generators proof input Y0 Y1 Y2 Y3
          (trace transcript proof input state).1
          (trace transcript proof input state).2.1) = true := by
  cases hp : publicIdentity input <;>
    cases h0 : Sigma.isIdentityEncoding proof.Y0 <;>
    cases h1 : Sigma.isIdentityEncoding proof.Y1 <;>
    cases h2 : Sigma.isIdentityEncoding proof.Y2 <;>
    cases h3 : Sigma.isIdentityEncoding proof.Y3 <;>
    simp only [verifyDirect, Guards, hp, h0, h1, h2, h3, Bool.false_eq_true, ↓reduceIte,
      Bool.true_eq_false, false_and, and_false, true_and, reduceCtorEq] <;>
    simpa only [trace] using finish_ok_iff transcript generators proof input
      (trace transcript proof input state)

/-- **C:** each implemented identity guard rejects, with every other input unrestricted. -/
theorem verify_reject_of_guard (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : CiphertextCiphertextEqualityProof) (input : Input) (state : transcript.State)
    (identity : input.firstPubkey.isIdentity = true ∨ input.secondPubkey.isIdentity = true ∨
      input.firstCommitment.isIdentity = true ∨ input.firstHandle.isIdentity = true ∨
      Sigma.isIdentityEncoding proof.Y0 = true ∨ Sigma.isIdentityEncoding proof.Y1 = true ∨
      Sigma.isIdentityEncoding proof.Y2 = true ∨ Sigma.isIdentityEncoding proof.Y3 = true) :
    (verifyDirect transcript generators proof input state).1 ≠ .ok () := by
  intro accepted
  obtain ⟨guards, _⟩ := (verify_ok_iff transcript generators proof input state).mp accepted
  rcases guards with ⟨hp, h0, h1, h2, h3⟩
  simp only [publicIdentity, Bool.or_eq_false_iff] at hp
  rcases hp with ⟨⟨⟨hpf, hps⟩, hcf⟩, hdf⟩
  rcases identity with h | h | h | h | h | h | h | h <;> simp_all

end CiphertextCiphertextEqualityProof

end Solanalib.Specs.SolanaZkSdk
