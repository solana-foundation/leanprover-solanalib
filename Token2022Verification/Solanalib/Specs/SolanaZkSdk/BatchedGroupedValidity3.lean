module

public import Solanalib.Specs.Curve25519Dalek.RistrettoOperations
public import Solanalib.Specs.SolanaZkSdk.GroupedValidity3

@[expose] public section

/-!
# Direct batched grouped-ciphertext validity verifier with three handles

This functional port follows `BatchedGroupedCiphertext3HandlesValidityProof::verify`
in `zk-sdk/src/sigma_proofs/batched_grouped_ciphertext_validity/handles_3.rs` at
revision `509d67bb656a61f1be121a66afebb4338401ffb0`. The wrapper checks the two
original commitments, obtains the batching challenge, combines each pair using the
source Dalek operations, and calls the direct three-handle verifier. There is no
identity check on the combined commitment or the optional third public key.
-/

namespace Solanalib.Specs.SolanaZkSdk.BatchedGroupedValidity3

open Curve25519Dalek

/-- The source newtype contains a standard three-handle validity proof. -/
structure Proof where
  inner : GroupedValidity3.Proof

/-- The source public keys and the two grouped ciphertexts, each with exactly three handles. -/
structure Statement where
  Pf : RistrettoPoint
  Ps : RistrettoPoint
  Pt : RistrettoPoint
  Clo : RistrettoPoint
  Chi : RistrettoPoint
  Dflo : RistrettoPoint
  Dfhi : RistrettoPoint
  Dslo : RistrettoPoint
  Dshi : RistrettoPoint
  Dtlo : RistrettoPoint
  Dthi : RistrettoPoint

/-- `GroupedElGamalCiphertext<3>::to_bytes` puts the commitment before its three handles. -/
def ciphertextBytes (C Df Ds Dt : RistrettoPoint) : List UInt8 :=
  C.compress.toList ++ Df.compress.toList ++ Ds.compress.toList ++ Dt.compress.toList

/-- Append the public context in source order. -/
def hashContext (transcript : SigmaTranscript) (statement : Statement)
    (state : transcript.State) : transcript.State :=
  let state := Sigma.appendPoint transcript state "first-pubkey" statement.Pf
  let state := Sigma.appendPoint transcript state "second-pubkey" statement.Ps
  let state := Sigma.appendPoint transcript state "third-pubkey" statement.Pt
  let state := Sigma.appendMessage transcript state "grouped-ciphertext-lo"
    (ciphertextBytes statement.Clo statement.Dflo statement.Dslo statement.Dtlo)
  Sigma.appendMessage transcript state "grouped-ciphertext-hi"
    (ciphertextBytes statement.Chi statement.Dfhi statement.Dshi statement.Dthi)

/-- Append the batched domain separator and the exact source handle count. -/
def prepare (transcript : SigmaTranscript) (statement : Statement)
    (state : transcript.State) : transcript.State :=
  let state := hashContext transcript statement state
  let state := Sigma.domainSep transcript state "batched-validity-proof"
  Sigma.appendU64 transcript state "handles" 3

/-- Total successful-path prefix, also used to describe honest data on rejecting paths. -/
def batchChallenge (transcript : SigmaTranscript) (statement : Statement)
    (state : transcript.State) : Scalar.Value × transcript.State :=
  Sigma.challengeScalar transcript (prepare transcript statement state) "t"

/-- Combine the commitment and each handle using direct Dalek addition and scalar multiplication. -/
def combine (statement : Statement) (t : Scalar.Value) : GroupedValidity3.Statement :=
  { Pf := statement.Pf
    Ps := statement.Ps
    Pt := statement.Pt
    C := statement.Clo.add (RistrettoPoint.scalarMul t statement.Chi)
    Df := statement.Dflo.add (RistrettoPoint.scalarMul t statement.Dfhi)
    Ds := statement.Dslo.add (RistrettoPoint.scalarMul t statement.Dshi)
    Dt := statement.Dtlo.add (RistrettoPoint.scalarMul t statement.Dthi) }

/-- Only the first two keys and the two original commitments are guarded in this wrapper. -/
def publicGuard (statement : Statement) : Bool :=
  statement.Pf.isIdentity || statement.Ps.isIdentity || statement.Clo.isIdentity ||
    statement.Chi.isIdentity

/-- Source verification with explicit transcript state, including every early return. -/
def verify (transcript : SigmaTranscript) (generators : SigmaGenerators) (proof : Proof)
    (statement : Statement) (state : transcript.State) :
    Except ValidityProofVerificationError Unit × transcript.State :=
  if publicGuard statement then
    (.error ⟨.IdentityPoint⟩, state)
  else
    let (t, state) := batchChallenge transcript statement state
    GroupedValidity3.verifyDirect transcript generators proof.inner (combine statement t) state

/-- Any guarded public identity rejects before the transcript is changed. -/
theorem verify_reject_of_identity (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (identity : statement.Pf.isIdentity = true ∨ statement.Ps.isIdentity = true ∨
      statement.Clo.isIdentity = true ∨ statement.Chi.isIdentity = true) :
    verify transcript generators proof statement state = (.error ⟨.IdentityPoint⟩, state) := by
  rcases identity with h | h | h | h <;> simp [verify, publicGuard, h]

/-- Any checked identity announcement prevents acceptance, irrespective of other guards. -/
theorem verify_reject_of_identity_announcement (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : Proof) (statement : Statement)
    (state : transcript.State)
    (identity : Sigma.isIdentityEncoding proof.inner.Y0 = true ∨
      Sigma.isIdentityEncoding proof.inner.Y1 = true ∨
      Sigma.isIdentityEncoding proof.inner.Y2 = true) :
    (verify transcript generators proof statement state).1 ≠ .ok () := by
  simp only [verify]
  split
  · simp
  · rw [GroupedValidity3.verifyDirect_reject_of_identity_announcement
      transcript generators proof.inner _ _ identity]
    simp

/-- Exact wrapper acceptance; the combined commitment is intentionally unguarded. -/
theorem verify_ok_iff (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State) :
    (verify transcript generators proof statement state).1 = .ok () ↔
      statement.Pf.isIdentity = false ∧ statement.Ps.isIdentity = false ∧
      statement.Clo.isIdentity = false ∧ statement.Chi.isIdentity = false ∧
      (GroupedValidity3.verifyDirect transcript generators proof.inner
        (combine statement (batchChallenge transcript statement state).1)
        (batchChallenge transcript statement state).2).1 = .ok () := by
  cases hf : statement.Pf.isIdentity <;> cases hs : statement.Ps.isIdentity <;>
    cases hlo : statement.Clo.isIdentity <;> cases hhi : statement.Chi.isIdentity <;>
      simp [verify, publicGuard, hf, hs, hlo, hhi]

end Solanalib.Specs.SolanaZkSdk.BatchedGroupedValidity3
