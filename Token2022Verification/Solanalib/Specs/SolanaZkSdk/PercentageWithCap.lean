module

public import Solanalib.Specs.SolanaZkSdk.SigmaCommon
public import Solanalib.Specs.Curve25519Dalek.RistrettoMsm
public import Solanalib.Specs.Curve25519Dalek.ScalarConstructors

@[expose] public section

/-!
# Direct percentage-with-cap verifier

The source is `zk-sdk/src/sigma_proofs/percentage_with_cap.rs` at revision
`509d67bb656a61f1be121a66afebb4338401ffb0`. The public guards precede context hashing.
All three announcement guards and decodings precede the primary challenge. Every failure
retains the state reached by the source. The final check uses the actual twelve-term Dalek
variable-time Straus implementation, including the negative max residual.

The transcript transitions and already constructed generators remain explicit inputs.
-/

namespace Solanalib.Specs.SolanaZkSdk

open Curve25519Dalek

/-- The source error newtype. -/
structure PercentageWithCapProofVerificationError where
  cause : SigmaProofVerificationError
  deriving DecidableEq, Repr

/-- The max-branch fields carried in the source proof. -/
structure PercentageMaxProof where
  Y_max_proof : Vector UInt8 32
  z_max_proof : Scalar.Value
  c_max_proof : Scalar.Value
  deriving DecidableEq, Repr

/-- The equality-branch fields carried in the source proof. -/
structure PercentageEqualityProof where
  Y_delta : Vector UInt8 32
  Y_claimed : Vector UInt8 32
  z_x : Scalar.Value
  z_delta : Scalar.Value
  z_claimed : Scalar.Value
  deriving DecidableEq, Repr

/-- `PercentageWithCapProof`, with its two source subproofs. -/
structure PercentageWithCapProof where
  percentage_max_proof : PercentageMaxProof
  percentage_equality_proof : PercentageEqualityProof
  deriving DecidableEq, Repr

namespace PercentageWithCapProof

/-- The source public context, followed by the protocol domain separator. -/
def prepare (transcript : SigmaTranscript) (C_max C_delta C_claimed : RistrettoPoint)
    (max_value : UInt64) (state : transcript.State) : transcript.State :=
  let state := Sigma.appendPoint transcript state "percentage-commitment" C_max
  let state := Sigma.appendPoint transcript state "delta-commitment" C_delta
  let state := Sigma.appendPoint transcript state "claimed-commitment" C_claimed
  let state := Sigma.appendU64 transcript state "max-value" max_value
  Sigma.domainSep transcript state "percentage-with-cap-proof"

/-- The complete announcement prefix, also defined for rejected proof data.
The verifier reaches this prefix only when all three announcement guards pass. -/
def appendAnnouncements (transcript : SigmaTranscript) (proof : PercentageWithCapProof)
    (state : transcript.State) : transcript.State :=
  let state := Sigma.appendCompressed transcript state "Y_max_proof"
    proof.percentage_max_proof.Y_max_proof
  let state := Sigma.appendCompressed transcript state "Y_delta"
    proof.percentage_equality_proof.Y_delta
  Sigma.appendCompressed transcript state "Y_claimed" proof.percentage_equality_proof.Y_claimed

/-- The three source byte-identity guards, preserving the state before the failed append. -/
def validateAnnouncements (transcript : SigmaTranscript) (proof : PercentageWithCapProof)
    (state : transcript.State) :
    Except PercentageWithCapProofVerificationError Unit × transcript.State :=
  if Sigma.isIdentityEncoding proof.percentage_max_proof.Y_max_proof then
    (.error ⟨.Transcript .ValidationError⟩, state)
  else
    let state := Sigma.appendCompressed transcript state "Y_max_proof"
      proof.percentage_max_proof.Y_max_proof
    if Sigma.isIdentityEncoding proof.percentage_equality_proof.Y_delta then
      (.error ⟨.Transcript .ValidationError⟩, state)
    else
      let state := Sigma.appendCompressed transcript state "Y_delta"
        proof.percentage_equality_proof.Y_delta
      if Sigma.isIdentityEncoding proof.percentage_equality_proof.Y_claimed then
        (.error ⟨.Transcript .ValidationError⟩, state)
      else
        (.ok (), Sigma.appendCompressed transcript state "Y_claimed"
          proof.percentage_equality_proof.Y_claimed)

/-- Source decoding order: max, delta, claimed. No challenge is drawn on failure. -/
def decodeAnnouncements (proof : PercentageWithCapProof) :
    Option (RistrettoPoint × RistrettoPoint × RistrettoPoint) := do
  let Y_max ← RistrettoPoint.decompress proof.percentage_max_proof.Y_max_proof
  let Y_delta ← RistrettoPoint.decompress proof.percentage_equality_proof.Y_delta
  let Y_claimed ← RistrettoPoint.decompress proof.percentage_equality_proof.Y_claimed
  pure (Y_max, Y_delta, Y_claimed)

/-- Append the scalar fields between the primary and folding challenges. -/
def appendResponses (transcript : SigmaTranscript) (proof : PercentageWithCapProof)
    (state : transcript.State) : transcript.State :=
  let state := Sigma.appendScalar transcript state "z_max"
    proof.percentage_max_proof.z_max_proof
  let state := Sigma.appendScalar transcript state "c_max_proof"
    proof.percentage_max_proof.c_max_proof
  let state := Sigma.appendScalar transcript state "z_x" proof.percentage_equality_proof.z_x
  let state := Sigma.appendScalar transcript state "z_delta_real"
    proof.percentage_equality_proof.z_delta
  Sigma.appendScalar transcript state "z_claimed" proof.percentage_equality_proof.z_claimed

/-- Draw `c`, subtract the max sub-challenge, append responses, then draw `w` in source order. -/
def challenges (transcript : SigmaTranscript) (proof : PercentageWithCapProof)
    (state : transcript.State) : (Scalar.Value × Scalar.Value × Scalar.Value) × transcript.State :=
  let (c, state) := Sigma.challengeScalar transcript state "c"
  let c_equality := Scalar.sub c proof.percentage_max_proof.c_max_proof
  let (w, state) := Sigma.challengeScalar transcript (appendResponses transcript proof state) "w"
  ((c, c_equality, w), state)

/-- The source twelve scalar coefficients, including left-associated negated products. -/
def checkScalars (proof : PercentageWithCapProof) (m c_equality w : Scalar.Value) :
    Vector Scalar.Value 12 :=
  let c_max := proof.percentage_max_proof.c_max_proof
  let ww := Scalar.mul w w
  #v[c_max, Scalar.mul (Scalar.neg c_max) m,
    Scalar.neg proof.percentage_max_proof.z_max_proof, Scalar.ONE,
    Scalar.mul w proof.percentage_equality_proof.z_x,
    Scalar.mul w proof.percentage_equality_proof.z_delta,
    Scalar.mul (Scalar.neg w) c_equality, Scalar.neg w,
    Scalar.mul ww proof.percentage_equality_proof.z_x,
    Scalar.mul ww proof.percentage_equality_proof.z_claimed,
    Scalar.mul (Scalar.neg ww) c_equality, Scalar.neg ww]

/-- The source twelve point inputs, in the same order as `checkScalars`. -/
def checkPoints (generators : SigmaGenerators) (C_max C_delta C_claimed : RistrettoPoint)
    (Y_max Y_delta Y_claimed : RistrettoPoint) : Vector RistrettoPoint 12 :=
  #v[C_max, generators.G, generators.H, Y_max, generators.G, generators.H,
    C_delta, Y_delta, generators.G, generators.H, C_claimed, Y_claimed]

/-- The final direct Dalek check after all guards and all three decodings succeed. -/
def finish (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : PercentageWithCapProof) (C_max C_delta C_claimed : RistrettoPoint)
    (m : Scalar.Value) (Y_max Y_delta Y_claimed : RistrettoPoint)
    (state : transcript.State) :
    Except PercentageWithCapProofVerificationError Unit × transcript.State :=
  let ((_, c_equality, w), state) := challenges transcript proof state
  let check := RistrettoPoint.vartimeMultiscalarMulN (checkScalars proof m c_equality w)
    (checkPoints generators C_max C_delta C_claimed Y_max Y_delta Y_claimed)
  if check.isIdentity then (.ok (), state)
  else (.error ⟨.AlgebraicRelation⟩, state)

/-- `PercentageWithCapProof::verify`, with every point and scalar operation functionalized. -/
def verifyDirect (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : PercentageWithCapProof) (C_max C_delta C_claimed : RistrettoPoint)
    (max_value : UInt64) (state : transcript.State) :
    Except PercentageWithCapProofVerificationError Unit × transcript.State :=
  if C_max.isIdentity || C_delta.isIdentity || C_claimed.isIdentity then
    (.error ⟨.IdentityPoint⟩, state)
  else
    let state := prepare transcript C_max C_delta C_claimed max_value state
    let m := Scalar.from_u64 max_value
    let (validation, state) := validateAnnouncements transcript proof state
    match validation with
    | .error error => (.error error, state)
    | .ok () =>
      match decodeAnnouncements proof with
      | none => (.error ⟨.Deserialization⟩, state)
      | some (Y_max, Y_delta, Y_claimed) =>
        finish transcript generators proof C_max C_delta C_claimed m
          Y_max Y_delta Y_claimed state

/-- Exactly the six implemented guard conditions; no scalar value is restricted. -/
def RawGuards (proof : PercentageWithCapProof) (C_max C_delta C_claimed : RistrettoPoint) :
    Prop :=
  C_max.isIdentity = false ∧ C_delta.isIdentity = false ∧ C_claimed.isIdentity = false ∧
  Sigma.isIdentityEncoding proof.percentage_max_proof.Y_max_proof = false ∧
  Sigma.isIdentityEncoding proof.percentage_equality_proof.Y_delta = false ∧
  Sigma.isIdentityEncoding proof.percentage_equality_proof.Y_claimed = false

/-- Decoding the tuple is equivalent to the three sequential source decoding successes. -/
theorem decodeAnnouncements_eq_some_iff (proof : PercentageWithCapProof)
    (Y_max Y_delta Y_claimed : RistrettoPoint) :
    decodeAnnouncements proof = some (Y_max, Y_delta, Y_claimed) ↔
      RistrettoPoint.decompress proof.percentage_max_proof.Y_max_proof = some Y_max ∧
      RistrettoPoint.decompress proof.percentage_equality_proof.Y_delta = some Y_delta ∧
      RistrettoPoint.decompress proof.percentage_equality_proof.Y_claimed = some Y_claimed := by
  cases hm : RistrettoPoint.decompress proof.percentage_max_proof.Y_max_proof <;>
    cases hd : RistrettoPoint.decompress proof.percentage_equality_proof.Y_delta <;>
    cases hc : RistrettoPoint.decompress proof.percentage_equality_proof.Y_claimed <;>
    simp [decodeAnnouncements, hm, hd, hc]

/-- Under the actual guards, the source reaches exactly the total announcement prefix. -/
theorem validateAnnouncements_of_guards (transcript : SigmaTranscript)
    (proof : PercentageWithCapProof) (state : transcript.State)
    (hm : Sigma.isIdentityEncoding proof.percentage_max_proof.Y_max_proof = false)
    (hd : Sigma.isIdentityEncoding proof.percentage_equality_proof.Y_delta = false)
    (hc : Sigma.isIdentityEncoding proof.percentage_equality_proof.Y_claimed = false) :
    validateAnnouncements transcript proof state =
      (.ok (), appendAnnouncements transcript proof state) := by
  simp only [validateAnnouncements, hm, hd, hc, Bool.false_eq_true, ↓reduceIte,
    appendAnnouncements]

/-- All source guards and decoding are necessary for success, for arbitrary raw proof data. -/
theorem verifyDirect_ok_iff (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : PercentageWithCapProof) (C_max C_delta C_claimed : RistrettoPoint)
    (max_value : UInt64) (state : transcript.State) :
    (verifyDirect transcript generators proof C_max C_delta C_claimed max_value state).1 =
        .ok () ↔
      RawGuards proof C_max C_delta C_claimed ∧
      ∃ Y_max Y_delta Y_claimed,
        decodeAnnouncements proof = some (Y_max, Y_delta, Y_claimed) ∧
        (finish transcript generators proof C_max C_delta C_claimed (Scalar.from_u64 max_value)
          Y_max Y_delta Y_claimed
          (appendAnnouncements transcript proof
            (prepare transcript C_max C_delta C_claimed max_value state))).1 = .ok () := by
  cases hmax : C_max.isIdentity <;> cases hdelta : C_delta.isIdentity <;>
    cases hclaimed : C_claimed.isIdentity <;>
    simp [verifyDirect, hmax, hdelta, hclaimed, RawGuards]
  cases hm : Sigma.isIdentityEncoding proof.percentage_max_proof.Y_max_proof <;>
    cases hd : Sigma.isIdentityEncoding proof.percentage_equality_proof.Y_delta <;>
    cases hc : Sigma.isIdentityEncoding proof.percentage_equality_proof.Y_claimed <;>
    simp [validateAnnouncements, hm, hd, hc]
  cases decoded : decodeAnnouncements proof with
  | none => simp
  | some points =>
    obtain ⟨Y_max, Y_delta, Y_claimed⟩ := points
    simp only [Option.some.injEq, Prod.mk.injEq, appendAnnouncements]
    constructor
    · intro h
      exact ⟨Y_max, Y_delta, Y_claimed, ⟨rfl, rfl, rfl⟩, h⟩
    · rintro ⟨_, _, _, ⟨rfl, rfl, rfl⟩, h⟩
      exact h

/-- Once the guards and decodings hold, the direct final MSM is the remaining check. -/
theorem verifyDirect_of_guards_decode (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : PercentageWithCapProof)
    (C_max C_delta C_claimed : RistrettoPoint) (max_value : UInt64)
    (Y_max Y_delta Y_claimed : RistrettoPoint) (state : transcript.State)
    (guards : RawGuards proof C_max C_delta C_claimed)
    (decoded : decodeAnnouncements proof = some (Y_max, Y_delta, Y_claimed)) :
    verifyDirect transcript generators proof C_max C_delta C_claimed max_value state =
      finish transcript generators proof C_max C_delta C_claimed (Scalar.from_u64 max_value)
        Y_max Y_delta Y_claimed
        (appendAnnouncements transcript proof
          (prepare transcript C_max C_delta C_claimed max_value state)) := by
  rcases guards with ⟨hmax, hdelta, hclaimed, hm, hd, hc⟩
  simp only [verifyDirect, hmax, hdelta, hclaimed, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, validateAnnouncements_of_guards transcript proof _ hm hd hc, decoded]

/-- A decoding failure occurs after the three announcement appends and before either
challenge. The preceding guards identify this precise source path and state. -/
theorem verifyDirect_reject_decompression (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : PercentageWithCapProof)
    (C_max C_delta C_claimed : RistrettoPoint) (max_value : UInt64)
    (state : transcript.State) (sourceGuards : RawGuards proof C_max C_delta C_claimed)
    (invalid : decodeAnnouncements proof = none) :
    verifyDirect transcript generators proof C_max C_delta C_claimed max_value state =
      (.error ⟨.Deserialization⟩,
        appendAnnouncements transcript proof
          (prepare transcript C_max C_delta C_claimed max_value state)) := by
  rcases sourceGuards with ⟨hmax, hdelta, hclaimed, hm, hd, hc⟩
  simp only [verifyDirect, hmax, hdelta, hclaimed, Bool.or_self, Bool.false_eq_true,
    ↓reduceIte, validateAnnouncements_of_guards transcript proof _ hm hd hc, invalid]

/-- The final branch accepts precisely when the actual source MSM is the identity. -/
theorem finish_ok_iff (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : PercentageWithCapProof) (C_max C_delta C_claimed : RistrettoPoint)
    (m : Scalar.Value) (Y_max Y_delta Y_claimed : RistrettoPoint)
    (state : transcript.State) :
    (finish transcript generators proof C_max C_delta C_claimed m
      Y_max Y_delta Y_claimed state).1 = .ok () ↔
    (RistrettoPoint.vartimeMultiscalarMulN
      (checkScalars proof m (challenges transcript proof state).1.2.1
        (challenges transcript proof state).1.2.2)
      (checkPoints generators C_max C_delta C_claimed Y_max Y_delta Y_claimed)).isIdentity =
        true := by
  simp only [finish]
  split <;> simp_all

/-- **C:** any public identity guard rejects. Other inputs and representations are unrestricted. -/
theorem verifyDirect_reject_public_identity (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : PercentageWithCapProof)
    (C_max C_delta C_claimed : RistrettoPoint) (max_value : UInt64)
    (state : transcript.State)
    (identity : C_max.isIdentity = true ∨ C_delta.isIdentity = true ∨
      C_claimed.isIdentity = true) :
    verifyDirect transcript generators proof C_max C_delta C_claimed max_value state =
      (.error ⟨.IdentityPoint⟩, state) := by
  rcases identity with hm | hd | hc <;> simp [verifyDirect, *]

/-- **C:** any identity announcement prevents success, including when an earlier guard fails. -/
theorem verifyDirect_reject_announcement_identity (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : PercentageWithCapProof)
    (C_max C_delta C_claimed : RistrettoPoint) (max_value : UInt64)
    (state : transcript.State)
    (identity : Sigma.isIdentityEncoding proof.percentage_max_proof.Y_max_proof = true ∨
      Sigma.isIdentityEncoding proof.percentage_equality_proof.Y_delta = true ∨
      Sigma.isIdentityEncoding proof.percentage_equality_proof.Y_claimed = true) :
    (verifyDirect transcript generators proof C_max C_delta C_claimed max_value state).1 ≠
      .ok () := by
  intro accepted
  have guards := ((verifyDirect_ok_iff transcript generators proof C_max C_delta C_claimed
    max_value state).mp accepted).1
  rcases guards with ⟨_, _, _, hm, hd, hc⟩
  rcases identity with h | h | h <;> simp_all

end PercentageWithCapProof

end Solanalib.Specs.SolanaZkSdk
