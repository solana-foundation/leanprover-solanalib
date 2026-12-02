module

public import Solanalib.Specs.SolanaZkSdk.SigmaCommon
public import Solanalib.Specs.Curve25519Dalek.RistrettoMsm

@[expose] public section

/-!
# Direct grouped-ciphertext validity verifier with two handles

This is the return-value and transcript-state slice of
`zk-sdk/src/sigma_proofs/grouped_ciphertext_validity/handles_2.rs` at revision
`509d67bb656a61f1be121a66afebb4338401ffb0`. The public wrapper and crate-local
`verify_direct` are separate: batched verification calls the latter and permits a
zero combined commitment. All scalar, point, decoding and MSM operations are concrete.
-/

namespace Solanalib.Specs.SolanaZkSdk.GroupedValidity2

open Curve25519Dalek

/-- The stored source announcement encodings and scalar responses. -/
structure Proof where
  Y0 : Vector UInt8 32
  Y1 : Vector UInt8 32
  Y2 : Vector UInt8 32
  zr : Scalar.Value
  zx : Scalar.Value
  deriving DecidableEq, Repr

/-- The source public keys, commitment and fixed pair of handles. -/
structure Statement where
  Pf : RistrettoPoint
  Ps : RistrettoPoint
  C : RistrettoPoint
  Df : RistrettoPoint
  Ds : RistrettoPoint
  deriving DecidableEq, Repr

/-- Public context byte order: first key, second key, commitment then both handles. -/
def hashContext (T : SigmaTranscript) (statement : Statement) (state : T.State) : T.State :=
  let state := Sigma.appendPoint T state "first-pubkey" statement.Pf
  let state := Sigma.appendPoint T state "second-pubkey" statement.Ps
  Sigma.appendMessage T state "grouped-ciphertext"
    (statement.C.compress.toList ++ statement.Df.compress.toList ++ statement.Ds.compress.toList)

/-- The source domain separator includes the little-endian handle count. -/
def domainSep (T : SigmaTranscript) (state : T.State) : T.State :=
  Sigma.appendU64 T (Sigma.domainSep T state "validity-proof") "handles" 2

/-- The successful announcement append trace, without a claim that validation passed. -/
def challengeState (T : SigmaTranscript) (proof : Proof) (state : T.State) : T.State :=
  let state := domainSep T state
  let state := Sigma.appendCompressed T state "Y_0" proof.Y0
  let state := Sigma.appendCompressed T state "Y_1" proof.Y1
  Sigma.appendCompressed T state "Y_2" proof.Y2

/-- The two actual reduced challenges and the final transcript state after the appends. -/
def finishChallenges (T : SigmaTranscript) (proof : Proof) (state : T.State) :
    Scalar.Value × Scalar.Value × T.State :=
  let (c, state) := Sigma.challengeScalar T state "c"
  let state := Sigma.appendScalar T state "z_r" proof.zr
  let state := Sigma.appendScalar T state "z_x" proof.zx
  let (w, state) := Sigma.challengeScalar T state "w"
  (c, w, state)

/-- A total transcript-prefix definition; rejected executions need not reach these challenges. -/
def challenges (T : SigmaTranscript) (proof : Proof) (state : T.State) :
    Scalar.Value × Scalar.Value × T.State :=
  finishChallenges T proof (challengeState T proof state)

/-- Source coefficient vector, receiving weights computed before announcement decoding. -/
def msmScalarsWithWeights (proof : Proof) (c w ww wn wwn : Scalar.Value) :
    Vector Scalar.Value 10 :=
  #v[proof.zr, proof.zx, Scalar.neg c, Scalar.neg Scalar.ONE,
    Scalar.mul w proof.zr, Scalar.mul wn c, wn,
    Scalar.mul ww proof.zr, Scalar.mul wwn c, wwn]

/-- Source scalar products and negations, in the exact ten-term MSM order. -/
def msmScalars (proof : Proof) (c w : Scalar.Value) : Vector Scalar.Value 10 :=
  let ww := Scalar.mul w w
  let wn := Scalar.neg w
  let wwn := Scalar.neg ww
  msmScalarsWithWeights proof c w ww wn wwn

/-- Source point order in the ten-term MSM. -/
def msmPoints (generators : SigmaGenerators) (statement : Statement)
    (Y0 Y1 Y2 : RistrettoPoint) : Vector RistrettoPoint 10 :=
  #v[generators.H, generators.G, statement.C, Y0, statement.Pf, statement.Df,
    Y1, statement.Ps, statement.Ds, Y2]

/-- The source MSM after its folding weights have already been computed. -/
def checkWithWeights (generators : SigmaGenerators) (proof : Proof) (statement : Statement)
    (Y0 Y1 Y2 : RistrettoPoint) (c w ww wn wwn : Scalar.Value) : RistrettoPoint :=
  RistrettoPoint.vartimeMultiscalarMulN (msmScalarsWithWeights proof c w ww wn wwn)
    (msmPoints generators statement Y0 Y1 Y2)

/-- The actual serial Dalek variable-time MSM used by the source. -/
def check (generators : SigmaGenerators) (proof : Proof) (statement : Statement)
    (Y0 Y1 Y2 : RistrettoPoint) (c w : Scalar.Value) : RistrettoPoint :=
  checkWithWeights generators proof statement Y0 Y1 Y2 c w
    (Scalar.mul w w) (Scalar.neg w) (Scalar.neg (Scalar.mul w w))

/-- Crate-local source verifier. Only `Y0` and `Y1` are validated as nonidentity here. -/
def verifyDirect (T : SigmaTranscript) (generators : SigmaGenerators) (proof : Proof)
    (statement : Statement) (state : T.State) :
    Except ValidityProofVerificationError Unit × T.State :=
  let state := domainSep T state
  if Sigma.isIdentityEncoding proof.Y0 then
    (.error ⟨.Transcript .ValidationError⟩, state)
  else
    let state := Sigma.appendCompressed T state "Y_0" proof.Y0
    if Sigma.isIdentityEncoding proof.Y1 then
      (.error ⟨.Transcript .ValidationError⟩, state)
    else
      let state := Sigma.appendCompressed T state "Y_1" proof.Y1
      let state := Sigma.appendCompressed T state "Y_2" proof.Y2
      let (c, w, state) := finishChallenges T proof state
      let ww := Scalar.mul w w
      let wn := Scalar.neg w
      let wwn := Scalar.neg ww
      match RistrettoPoint.decompress proof.Y0 with
      | none => (.error ⟨.Deserialization⟩, state)
      | some Y0 =>
        match RistrettoPoint.decompress proof.Y1 with
        | none => (.error ⟨.Deserialization⟩, state)
        | some Y1 =>
          match RistrettoPoint.decompress proof.Y2 with
          | none => (.error ⟨.Deserialization⟩, state)
          | some Y2 =>
            if (checkWithWeights generators proof statement Y0 Y1 Y2 c w ww wn wwn).isIdentity then
              (.ok (), state)
            else (.error ⟨.AlgebraicRelation⟩, state)

/-- Public verifier: only the first public key and commitment are guarded. -/
def verify (T : SigmaTranscript) (generators : SigmaGenerators) (proof : Proof)
    (statement : Statement) (state : T.State) :
    Except ValidityProofVerificationError Unit × T.State :=
  if statement.Pf.isIdentity || statement.C.isIdentity then
    (.error ⟨.IdentityPoint⟩, state)
  else verifyDirect T generators proof statement (hashContext T statement state)

/-- Raw direct acceptance determines precisely the announcement guards and MSM check. -/
theorem verifyDirect_ok_iff (T : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : T.State) :
    (verifyDirect T generators proof statement state).1 = .ok () ↔
      Sigma.isIdentityEncoding proof.Y0 = false ∧
      Sigma.isIdentityEncoding proof.Y1 = false ∧
      ∃ Y0 Y1 Y2,
        RistrettoPoint.decompress proof.Y0 = some Y0 ∧
        RistrettoPoint.decompress proof.Y1 = some Y1 ∧
        RistrettoPoint.decompress proof.Y2 = some Y2 ∧
        (check generators proof statement Y0 Y1 Y2
          (challenges T proof state).1 (challenges T proof state).2.1).isIdentity = true := by
  cases h0 : Sigma.isIdentityEncoding proof.Y0 <;>
    cases h1 : Sigma.isIdentityEncoding proof.Y1
  all_goals simp_all [verifyDirect]
  cases d0 : RistrettoPoint.decompress proof.Y0 <;>
    cases d1 : RistrettoPoint.decompress proof.Y1 <;>
    cases d2 : RistrettoPoint.decompress proof.Y2
  all_goals simp_all
  split <;> simp_all [challenges, challengeState, check]

/-- Raw public acceptance additionally supplies exactly the two public guards. -/
theorem verify_ok_iff (T : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : T.State) :
    (verify T generators proof statement state).1 = .ok () ↔
      statement.Pf.isIdentity = false ∧ statement.C.isIdentity = false ∧
      (verifyDirect T generators proof statement (hashContext T statement state)).1 = .ok () := by
  unfold verify
  cases hf : statement.Pf.isIdentity <;> cases hc : statement.C.isIdentity <;> simp

/-- **C:** either public identity guard rejects before any transcript update. -/
theorem verify_reject_public (T : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : T.State)
    (identity : statement.Pf.isIdentity = true ∨ statement.C.isIdentity = true) :
    verify T generators proof statement state = (.error ⟨.IdentityPoint⟩, state) := by
  rcases identity with hf | hc
  · simp [verify, hf]
  · simp [verify, hc]

/-- **C:** either guarded announcement identity prevents direct acceptance, regardless of
the other announcement bytes, scalars, public points or generators. -/
theorem verifyDirect_reject_announcement (T : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : T.State)
    (identity : Sigma.isIdentityEncoding proof.Y0 = true ∨
      Sigma.isIdentityEncoding proof.Y1 = true) :
    (verifyDirect T generators proof statement state).1 ≠ .ok () := by
  intro accepted
  have guards := (verifyDirect_ok_iff T generators proof statement state).mp accepted
  rcases identity with h | h <;> simp_all

/-- **C:** the same rejection holds through the public wrapper, with no earlier-guard premise. -/
theorem verify_reject_announcement (T : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : T.State)
    (identity : Sigma.isIdentityEncoding proof.Y0 = true ∨
      Sigma.isIdentityEncoding proof.Y1 = true) :
    (verify T generators proof statement state).1 ≠ .ok () := by
  intro accepted
  have guards := (verify_ok_iff T generators proof statement state).mp accepted
  exact verifyDirect_reject_announcement T generators proof statement _ identity guards.2.2

end Solanalib.Specs.SolanaZkSdk.GroupedValidity2
