module

public import Solanalib.Contracts.Family
public import Solanalib.Specs.SolanaZkSdk.PubkeyValidity

@[expose] public section

/-!
# Contract for the functional pubkey verifier

The family retains the point and transcript provider choices. Its witnesses establish execution
of this Lean model, including error states. They do not discharge the provider boundaries or
prove a Rust implementation. See `source-notes/functional-zk-verifiers.md`.
-/

namespace Solanalib.Specs.SolanaZkSdk.PubkeyValidityProof

/-- A contract family for the source-shaped verifier at any explicit backend. -/
def verify_contract : Solanalib.Contracts.Model.Family where
  Index := PubkeyVerifierBackend
  State := fun backend => backend.Transcript
  Args := fun backend => PubkeyValidityProof × backend.Point
  Value := fun _ => Except PubkeyValidityProofVerificationError Unit
  Unwind := fun _ => Empty
  Terminal := fun _ => Empty
  contract := fun backend => Solanalib.Contracts.Model.returning (fun _ _ => True)
    (fun before args value after => verify backend args.1 args.2 before = (value, after))

/-- Finite returned executions of the pure verifier, for every backend. -/
def verify_run : Solanalib.Contracts.Model.FamilyRun verify_contract := fun backend =>
  Solanalib.Contracts.Model.returnsOf (fun before args => verify backend args.1 args.2 before)

/-- Universal correctness of this reference family, without provider correctness assumptions. -/
theorem verify_reference :
    Solanalib.Contracts.Model.FamilyReference verify_contract verify_run := by
  intro backend before args outcome _ execution
  cases outcome with
  | returned value after => exact execution
  | unwound reason _ => cases reason
  | terminated reason => cases reason

/-- A finite test backend used solely to witness a nonempty contract and an execution.
Its single point is the identity; it does not implement Dalek or Merlin. -/
abbrev verify_sample : PubkeyVerifierBackend where
  Point := Unit
  Transcript := Unit
  compress := fun _ => compressedIdentity
  isIdentity := fun _ => true
  decompress := fun _ => some ()
  vartimeMultiscalarMul := fun _ _ => ()
  H := ()
  appendMessage := fun state _ _ => state
  challengeBytes := fun state _ => (Vector.replicate 64 0, state)

/-- The sample supplies concrete initial state and arguments. -/
theorem verify_satisfiable :
    Solanalib.Contracts.Model.FamilySatisfiable verify_contract verify_sample :=
  ⟨(), (⟨compressedIdentity, Curve25519Dalek.Scalar.ZERO⟩, ()), True.intro⟩

/-- The sample executes the identity rejection branch, retaining its transcript state. -/
theorem verify_has_execution :
    Solanalib.Contracts.Model.FamilyHasExecution verify_contract verify_run verify_sample :=
  ⟨(), (⟨compressedIdentity, Curve25519Dalek.Scalar.ZERO⟩, ()),
    .returned (.error ⟨.IdentityPoint⟩) (), True.intro, rfl⟩

end Solanalib.Specs.SolanaZkSdk.PubkeyValidityProof
