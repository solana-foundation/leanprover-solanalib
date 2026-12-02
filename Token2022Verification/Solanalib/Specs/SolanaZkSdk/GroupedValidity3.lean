module

public import Solanalib.Specs.SolanaZkSdk.SigmaCommon
public import Solanalib.Specs.Curve25519Dalek.RistrettoMsm

@[expose] public section

/-!
# Direct grouped-ciphertext validity verifier with three handles

The state transitions, errors and thirteen-term scalar calculation follow
`zk-sdk/src/sigma_proofs/grouped_ciphertext_validity/handles_3.rs` at revision
`509d67bb656a61f1be121a66afebb4338401ffb0`. The public wrapper rejects the first
and second public keys and commitment when they are identities. The internal verifier
omits those public guards, as required by the batched verifier. The third key and its
announcement can be the identity.
-/

namespace Solanalib.Specs.SolanaZkSdk.GroupedValidity3

open Curve25519Dalek

/-- The four compressed announcements and two stored scalar responses. -/
structure Proof where
  Y0 : Vector UInt8 32
  Y1 : Vector UInt8 32
  Y2 : Vector UInt8 32
  Y3 : Vector UInt8 32
  zr : Scalar.Value
  zx : Scalar.Value
  deriving DecidableEq, Repr

/-- The three public keys, commitment and three decryption handles. -/
structure Statement where
  Pf : RistrettoPoint
  Ps : RistrettoPoint
  Pt : RistrettoPoint
  C : RistrettoPoint
  Df : RistrettoPoint
  Ds : RistrettoPoint
  Dt : RistrettoPoint

/-- The exact source context absorption, including commitment then handles in byte order. -/
def hashContext (transcript : SigmaTranscript) (statement : Statement)
    (state : transcript.State) : transcript.State :=
  let state := Sigma.appendPoint transcript state "first-pubkey" statement.Pf
  let state := Sigma.appendPoint transcript state "second-pubkey" statement.Ps
  let state := Sigma.appendPoint transcript state "third-pubkey" statement.Pt
  Sigma.appendMessage transcript state "grouped-ciphertext"
    (statement.C.compress.toList ++ statement.Df.compress.toList ++
      statement.Ds.compress.toList ++ statement.Dt.compress.toList)

/-- Both messages in `grouped_ciphertext_validity_proof_domain_separator(3)`. -/
def domainSep (transcript : SigmaTranscript) (state : transcript.State) : transcript.State :=
  Sigma.appendU64 transcript (Sigma.domainSep transcript state "validity-proof") "handles" 3

/-- State after the four successful announcement appends. Validation is performed by
`verifyDirect`; this total observation also describes the hypothetical successful path. -/
def announcementState (transcript : SigmaTranscript) (proof : Proof)
    (state : transcript.State) : transcript.State :=
  let state := domainSep transcript state
  let state := Sigma.appendCompressed transcript state "Y_0" proof.Y0
  let state := Sigma.appendCompressed transcript state "Y_1" proof.Y1
  let state := Sigma.appendCompressed transcript state "Y_2" proof.Y2
  Sigma.appendCompressed transcript state "Y_3" proof.Y3

/-- The source challenge draws after the announcement appends, with both scalar responses
absorbed before `w`. -/
def finishChallenges (transcript : SigmaTranscript) (proof : Proof) (state : transcript.State) :
    Scalar.Value × Scalar.Value × transcript.State :=
  let (c, state) := Sigma.challengeScalar transcript state "c"
  let state := Sigma.appendScalar transcript state "z_r" proof.zr
  let state := Sigma.appendScalar transcript state "z_x" proof.zx
  let (w, state) := Sigma.challengeScalar transcript state "w"
  (c, w, state)

/-- The complete successful source transcript trace, also defined for rejected inputs. -/
def challenges (transcript : SigmaTranscript) (proof : Proof) (state : transcript.State) :
    Scalar.Value × Scalar.Value × transcript.State :=
  finishChallenges transcript proof (announcementState transcript proof state)

/-- The thirteen source MSM coefficients after the earlier weight calculations. -/
def msmScalarsWithWeights (proof : Proof) (c w ww www nw nww nwww : Scalar.Value) :
    Vector Scalar.Value 13 :=
  #v[proof.zr, proof.zx, Scalar.neg c, Scalar.neg Scalar.ONE,
    Scalar.mul w proof.zr, Scalar.mul nw c, nw,
    Scalar.mul ww proof.zr, Scalar.mul nww c, nww,
    Scalar.mul www proof.zr, Scalar.mul nwww c, nwww]

/-- Total observation of the complete source scalar calculation. -/
def msmScalars (proof : Proof) (c w : Scalar.Value) : Vector Scalar.Value 13 :=
  let ww := Scalar.mul w w
  let www := Scalar.mul w ww
  let nw := Scalar.neg w
  let nww := Scalar.neg ww
  let nwww := Scalar.neg www
  msmScalarsWithWeights proof c w ww www nw nww nwww

/-- The source point ordering, including the three optional identity handles. -/
def msmPoints (generators : SigmaGenerators) (statement : Statement)
    (Y0 Y1 Y2 Y3 : RistrettoPoint) : Vector RistrettoPoint 13 :=
  #v[generators.H, generators.G, statement.C, Y0,
    statement.Pf, statement.Df, Y1, statement.Ps, statement.Ds, Y2,
    statement.Pt, statement.Dt, Y3]

/-- Sequential announcement decoding followed by the direct thirteen-term Dalek Straus call. -/
def finish (generators : SigmaGenerators) (proof : Proof) (statement : Statement)
    (c w : Scalar.Value) : Except ValidityProofVerificationError Unit :=
  let ww := Scalar.mul w w
  let www := Scalar.mul w ww
  let nw := Scalar.neg w
  let nww := Scalar.neg ww
  let nwww := Scalar.neg www
  match RistrettoPoint.decompress proof.Y0 with
  | none => .error ⟨.Deserialization⟩
  | some Y0 =>
    match RistrettoPoint.decompress proof.Y1 with
    | none => .error ⟨.Deserialization⟩
    | some Y1 =>
      match RistrettoPoint.decompress proof.Y2 with
      | none => .error ⟨.Deserialization⟩
      | some Y2 =>
        match RistrettoPoint.decompress proof.Y3 with
        | none => .error ⟨.Deserialization⟩
        | some Y3 =>
          let check := RistrettoPoint.vartimeMultiscalarMulN
            (msmScalarsWithWeights proof c w ww www nw nww nwww)
            (msmPoints generators statement Y0 Y1 Y2 Y3)
          if check.isIdentity then .ok () else .error ⟨.AlgebraicRelation⟩

/-- The internal source verifier. Failure retains exactly the state at the failed check. -/
def verifyDirect (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State) :
    Except ValidityProofVerificationError Unit × transcript.State :=
  let state0 := domainSep transcript state
  if Sigma.isIdentityEncoding proof.Y0 then
    (.error ⟨.Transcript .ValidationError⟩, state0)
  else
    let state1 := Sigma.appendCompressed transcript state0 "Y_0" proof.Y0
    if Sigma.isIdentityEncoding proof.Y1 then
      (.error ⟨.Transcript .ValidationError⟩, state1)
    else
      let state2 := Sigma.appendCompressed transcript state1 "Y_1" proof.Y1
      if Sigma.isIdentityEncoding proof.Y2 then
        (.error ⟨.Transcript .ValidationError⟩, state2)
      else
        let state3 := Sigma.appendCompressed transcript state2 "Y_2" proof.Y2
        let state4 := Sigma.appendCompressed transcript state3 "Y_3" proof.Y3
        let (c, w, state) := finishChallenges transcript proof state4
        (finish generators proof statement c w, state)

/-- Public source verifier: three public guards precede every transcript mutation. -/
def verify (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State) :
    Except ValidityProofVerificationError Unit × transcript.State :=
  if statement.Pf.isIdentity || statement.Ps.isIdentity || statement.C.isIdentity then
    (.error ⟨.IdentityPoint⟩, state)
  else
    verifyDirect transcript generators proof statement (hashContext transcript statement state)

/-- Any guarded public identity rejects without changing the transcript. -/
theorem verify_reject_of_identity (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (identity : statement.Pf.isIdentity = true ∨ statement.Ps.isIdentity = true ∨
      statement.C.isIdentity = true) :
    verify transcript generators proof statement state = (.error ⟨.IdentityPoint⟩, state) := by
  rcases identity with h | h | h <;> simp [verify, h]

/-- A guarded identity announcement rejects even when an earlier guard also rejects. -/
theorem verifyDirect_reject_of_identity_announcement (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : Proof) (statement : Statement)
    (state : transcript.State)
    (identity : Sigma.isIdentityEncoding proof.Y0 = true ∨
      Sigma.isIdentityEncoding proof.Y1 = true ∨ Sigma.isIdentityEncoding proof.Y2 = true) :
    (verifyDirect transcript generators proof statement state).1 =
      .error ⟨.Transcript .ValidationError⟩ := by
  rcases identity with h | h | h <;>
    simp only [verifyDirect, h] <;> split <;> simp_all <;> split <;> simp_all

/-- **C:** a guarded identity announcement makes the public verifier return an error.
Earlier public and announcement guards are unrestricted and may themselves reject. -/
theorem verify_reject_of_identity_announcement (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : Proof) (statement : Statement)
    (state : transcript.State)
    (identity : Sigma.isIdentityEncoding proof.Y0 = true ∨
      Sigma.isIdentityEncoding proof.Y1 = true ∨ Sigma.isIdentityEncoding proof.Y2 = true) :
    ∃ error, (verify transcript generators proof statement state).1 = .error error := by
  unfold verify
  split
  · exact ⟨⟨.IdentityPoint⟩, rfl⟩
  · exact ⟨⟨.Transcript .ValidationError⟩,
      verifyDirect_reject_of_identity_announcement transcript generators proof statement _ identity⟩

/-- Exact control-flow acceptance with the guards and sequential decoding kept explicit. -/
theorem verifyDirect_ok_iff (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State) :
    (verifyDirect transcript generators proof statement state).1 = .ok () ↔
      Sigma.isIdentityEncoding proof.Y0 = false ∧
      Sigma.isIdentityEncoding proof.Y1 = false ∧
      Sigma.isIdentityEncoding proof.Y2 = false ∧
      finish generators proof statement (challenges transcript proof state).1
        (challenges transcript proof state).2.1 = .ok () := by
  simp only [verifyDirect, challenges, announcementState]
  split <;> simp_all
  split <;> simp_all
  split <;> simp_all

/-- Exact public wrapper acceptance, with the original state preserved for context absorption. -/
theorem verify_ok_iff (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State) :
    (verify transcript generators proof statement state).1 = .ok () ↔
      statement.Pf.isIdentity = false ∧ statement.Ps.isIdentity = false ∧
      statement.C.isIdentity = false ∧
      (verifyDirect transcript generators proof statement
        (hashContext transcript statement state)).1 = .ok () := by
  cases hp : statement.Pf.isIdentity <;>
    cases hs : statement.Ps.isIdentity <;>
    cases hc : statement.C.isIdentity <;> simp [verify, hp, hs, hc]

end Solanalib.Specs.SolanaZkSdk.GroupedValidity3
