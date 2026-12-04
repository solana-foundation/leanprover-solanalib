module

public import Solanalib.Specs.Curve25519Dalek.RistrettoOperations
public import Solanalib.Specs.SolanaZkSdk.GroupedValidity2

@[expose] public section

/-!
# Direct batched grouped validity verifier with two handles

The wrapper follows `sigma_proofs/batched_grouped_ciphertext_validity/handles_2.rs`
at SDK revision `509d67bb656a61f1be121a66afebb4338401ffb0`. The original
commitments are checked before hashing. Combining the instances calls the direct Dalek
variable-base multiplication and addition. The combined instance enters `verify_direct`,
so its commitment is not subjected to the public commitment guard a second time.
-/

namespace Solanalib.Specs.SolanaZkSdk.BatchedGroupedValidity2

open Curve25519Dalek

/-- The source newtype around the unbatched proof. -/
structure Proof where
  inner : GroupedValidity2.Proof

/-- The two component ciphertexts and their common public keys. -/
structure Statement where
  Pf : RistrettoPoint
  Ps : RistrettoPoint
  Clo : RistrettoPoint
  Chi : RistrettoPoint
  Dflo : RistrettoPoint
  Dfhi : RistrettoPoint
  Dslo : RistrettoPoint
  Dshi : RistrettoPoint

/-- Source serialization of a grouped ciphertext: commitment followed by its two handles. -/
def ciphertextBytes (C Df Ds : RistrettoPoint) : List UInt8 :=
  C.compress.toList ++ Df.compress.toList ++ Ds.compress.toList

/-- The exact four context messages and their order. -/
def hashContext (transcript : SigmaTranscript) (statement : Statement)
    (state : transcript.State) : transcript.State :=
  let state := Sigma.appendPoint transcript state "first-pubkey" statement.Pf
  let state := Sigma.appendPoint transcript state "second-pubkey" statement.Ps
  let state := Sigma.appendMessage transcript state "grouped-ciphertext-lo"
    (ciphertextBytes statement.Clo statement.Dflo statement.Dslo)
  Sigma.appendMessage transcript state "grouped-ciphertext-hi"
    (ciphertextBytes statement.Chi statement.Dfhi statement.Dshi)

/-- The context and two source domain-separation messages preceding the batch challenge. -/
def prepare (transcript : SigmaTranscript) (statement : Statement)
    (state : transcript.State) : transcript.State :=
  Sigma.appendU64 transcript
    (Sigma.domainSep transcript (hashContext transcript statement state) "batched-validity-proof")
    "handles" 2

/-- The total successful-path prefix producing the source batching challenge `t`. -/
def batchChallenge (transcript : SigmaTranscript) (statement : Statement)
    (state : transcript.State) : Scalar.Value × transcript.State :=
  Sigma.challengeScalar transcript (prepare transcript statement state) "t"

/-- The actual source point arithmetic for the combined commitment and handles. -/
def combine (statement : Statement) (t : Scalar.Value) : GroupedValidity2.Statement where
  Pf := statement.Pf
  Ps := statement.Ps
  C := statement.Clo.add (RistrettoPoint.scalarMul t statement.Chi)
  Df := statement.Dflo.add (RistrettoPoint.scalarMul t statement.Dfhi)
  Ds := statement.Dslo.add (RistrettoPoint.scalarMul t statement.Dshi)

/-- Every source public identity guard, with no guard on the optional second key. -/
def publicIdentity (statement : Statement) : Bool :=
  statement.Pf.isIdentity || statement.Clo.isIdentity || statement.Chi.isIdentity

/-- The direct source wrapper, retaining transcript state at every return. -/
def verify (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State) :
    Except ValidityProofVerificationError Unit × transcript.State :=
  if publicIdentity statement then
    (.error ⟨.IdentityPoint⟩, state)
  else
    let (t, state) := batchChallenge transcript statement state
    GroupedValidity2.verifyDirect transcript generators proof.inner (combine statement t) state

/-- Rejection by an original public point occurs before any transcript update. -/
theorem verify_reject_public_identity (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : Proof) (statement : Statement)
    (state : transcript.State) (identity : publicIdentity statement = true) :
    verify transcript generators proof statement state = (.error ⟨.IdentityPoint⟩, state) := by
  simp only [verify, identity, ↓reduceIte]

/-- The first public key may not be the identity, independently of all other inputs. -/
theorem verify_reject_first_key (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (identity : statement.Pf.isIdentity = true) :
    verify transcript generators proof statement state = (.error ⟨.IdentityPoint⟩, state) := by
  apply verify_reject_public_identity
  simp only [publicIdentity, identity, Bool.true_or]

/-- The low commitment guard applies even when its eventual combined contribution is zero. -/
theorem verify_reject_low_commitment (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : Proof) (statement : Statement)
    (state : transcript.State) (identity : statement.Clo.isIdentity = true) :
    verify transcript generators proof statement state = (.error ⟨.IdentityPoint⟩, state) := by
  apply verify_reject_public_identity
  simp only [publicIdentity, identity, Bool.or_true, Bool.true_or]

/-- The high commitment guard applies even when the batch challenge is zero. -/
theorem verify_reject_high_commitment (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : Proof) (statement : Statement)
    (state : transcript.State) (identity : statement.Chi.isIdentity = true) :
    verify transcript generators proof statement state = (.error ⟨.IdentityPoint⟩, state) := by
  apply verify_reject_public_identity
  simp only [publicIdentity, identity, Bool.or_true]

/-- After its own guards, the source calls the base direct verifier on the combined instance. -/
theorem verify_of_public_nonidentity (transcript : SigmaTranscript)
    (generators : SigmaGenerators) (proof : Proof) (statement : Statement)
    (state : transcript.State) (nonidentity : publicIdentity statement = false) :
    verify transcript generators proof statement state =
      GroupedValidity2.verifyDirect transcript generators proof.inner
        (combine statement (batchChallenge transcript statement state).1)
        (batchChallenge transcript statement state).2 := by
  simp only [verify, nonidentity, Bool.false_eq_true, ↓reduceIte]

/-- Acceptance supplies precisely the original public guards and the direct sub-verification. -/
theorem verify_ok_iff (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State) :
    (verify transcript generators proof statement state).1 = .ok () ↔
      statement.Pf.isIdentity = false ∧ statement.Clo.isIdentity = false ∧
      statement.Chi.isIdentity = false ∧
      (GroupedValidity2.verifyDirect transcript generators proof.inner
        (combine statement (batchChallenge transcript statement state).1)
        (batchChallenge transcript statement state).2).1 = .ok () := by
  unfold verify publicIdentity
  cases hf : statement.Pf.isIdentity <;> cases hlo : statement.Clo.isIdentity <;>
    cases hhi : statement.Chi.isIdentity <;> simp

/-- **C:** each guarded announcement prevents acceptance without any point-validity premise. -/
theorem verify_reject_announcement (transcript : SigmaTranscript) (generators : SigmaGenerators)
    (proof : Proof) (statement : Statement) (state : transcript.State)
    (identity : Sigma.isIdentityEncoding proof.inner.Y0 = true ∨
      Sigma.isIdentityEncoding proof.inner.Y1 = true) :
    (verify transcript generators proof statement state).1 ≠ .ok () := by
  intro accepted
  have acceptedDirect := (verify_ok_iff transcript generators proof statement state).mp accepted
  exact GroupedValidity2.verifyDirect_reject_announcement transcript generators proof.inner
    _ _ identity acceptedDirect.2.2.2

end Solanalib.Specs.SolanaZkSdk.BatchedGroupedValidity2
