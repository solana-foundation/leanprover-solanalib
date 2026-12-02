module

public import Solanalib.Contracts.Family
public import Solanalib.Specs.SolanaZkSdk.ZeroCiphertextDirect
public import Solanalib.Specs.SolanaZkSdk.CiphertextCommitmentEquality
public import Solanalib.Specs.SolanaZkSdk.CiphertextCiphertextEquality
public import Solanalib.Specs.SolanaZkSdk.GroupedValidity2
public import Solanalib.Specs.SolanaZkSdk.GroupedValidity3
public import Solanalib.Specs.SolanaZkSdk.BatchedGroupedValidity2
public import Solanalib.Specs.SolanaZkSdk.BatchedGroupedValidity3
public import Solanalib.Specs.SolanaZkSdk.PercentageWithCap

@[expose] public section

/-!
# Execution contracts for the direct sigma-proof verifiers

Each family fixes an explicit transcript provider and describes the exact returned error
or success together with the resulting transcript state. Preconditions are `True`, including
on inputs rejected by the verifier. The witnesses establish executions of these Lean functions;
they do not establish Rust equivalence, Merlin behavior or cryptographic proof validity.
The separate mathematical theorems establish the verifier equations and guard classifications.
-/

namespace Solanalib.Specs.SolanaZkSdk

open Curve25519Dalek

namespace SigmaContracts

/-- The exact signature shared by the returned executions registered below. -/
abbrev Execute (Args Error : Type) :=
  (transcript : SigmaTranscript) → transcript.State → Args →
    Except Error Unit × transcript.State

/-- A finite transcript instantiation for nonvacuity witnesses, without a Merlin claim. -/
abbrev sampleTranscript : SigmaTranscript where
  State := Unit
  appendMessage := fun state _ _ => state
  challengeBytes := fun state _ => (Vector.replicate 64 0, state)

/-- Identity generators are allowed by the execution contracts; no algebraic premise is added. -/
def sampleGenerators : SigmaGenerators := ⟨RistrettoPoint.identity, RistrettoPoint.identity⟩

end SigmaContracts

namespace ZeroCiphertextProof

/-- The source generator, proof and all three public-point inputs. -/
structure VerifyArgs where
  H : RistrettoPoint
  proof : ZeroCiphertextProof
  P : RistrettoPoint
  C : RistrettoPoint
  D : RistrettoPoint

/-- The full direct zero-ciphertext verifier in the shared execution signature. -/
def verify_execute : SigmaContracts.Execute VerifyArgs ZeroCiphertextProofVerificationError :=
  fun transcript state args =>
    verifyDirect transcript args.H args.proof args.P args.C args.D state

/-- The exact return and transcript state for every supplied transcript provider. -/
def verify_contract : Solanalib.Contracts.Model.Family where
  Index := SigmaTranscript
  State := fun transcript => transcript.State
  Args := fun _ => VerifyArgs
  Value := fun _ => Except ZeroCiphertextProofVerificationError Unit
  Unwind := fun _ => Empty
  Terminal := fun _ => Empty
  contract := fun transcript => Solanalib.Contracts.Model.returning (fun _ _ => True)
    (fun before args value after => verify_execute transcript before args = (value, after))

/-- Finite returned executions of the direct source port. -/
def verify_run : Solanalib.Contracts.Model.FamilyRun verify_contract := fun transcript =>
  Solanalib.Contracts.Model.returnsOf (verify_execute transcript)

/-- This reference relation describes the concrete Lean verifier on every input. -/
theorem verify_reference :
    Solanalib.Contracts.Model.FamilyReference verify_contract verify_run := by
  intro transcript before args outcome _ execution
  cases outcome with
  | returned value after => exact execution
  | unwound reason _ => cases reason
  | terminated reason => cases reason

/-- The unit-state transcript sample returns 64 zero bytes for every challenge. -/
abbrev verify_sample : SigmaTranscript := SigmaContracts.sampleTranscript

/-- Identity points and zero proof fields supply a sample without imposing source guards. -/
def verify_sample_args : VerifyArgs :=
  ⟨RistrettoPoint.identity, ⟨Sigma.compressedIdentity, Sigma.compressedIdentity, Scalar.ZERO⟩,
    RistrettoPoint.identity, RistrettoPoint.identity, RistrettoPoint.identity⟩

/-- The registered family has an inhabited unrestricted precondition. -/
theorem verify_satisfiable :
    Solanalib.Contracts.Model.FamilySatisfiable verify_contract verify_sample :=
  ⟨(), verify_sample_args, True.intro⟩

/-- The concrete sample has a finite returned execution of the exact verifier. -/
theorem verify_has_execution :
    Solanalib.Contracts.Model.FamilyHasExecution verify_contract verify_run verify_sample :=
  ⟨(), verify_sample_args,
    .returned (verify_execute verify_sample () verify_sample_args).1
      (verify_execute verify_sample () verify_sample_args).2, True.intro, rfl⟩

end ZeroCiphertextProof

namespace CiphertextCommitmentEqualityProof

/-- All constructed generators, proof fields and source public inputs. -/
structure VerifyArgs where
  generators : SigmaGenerators
  proof : CiphertextCommitmentEqualityProof
  input : Input

/-- The full direct ciphertext–commitment verifier in the shared execution signature. -/
def verify_execute : SigmaContracts.Execute VerifyArgs EqualityProofVerificationError :=
  fun transcript state args =>
    verifyDirect transcript args.generators args.proof args.input state

/-- The exact return and transcript state for every supplied transcript provider. -/
def verify_contract : Solanalib.Contracts.Model.Family where
  Index := SigmaTranscript
  State := fun transcript => transcript.State
  Args := fun _ => VerifyArgs
  Value := fun _ => Except EqualityProofVerificationError Unit
  Unwind := fun _ => Empty
  Terminal := fun _ => Empty
  contract := fun transcript => Solanalib.Contracts.Model.returning (fun _ _ => True)
    (fun before args value after => verify_execute transcript before args = (value, after))

/-- Finite returned executions of the direct source port. -/
def verify_run : Solanalib.Contracts.Model.FamilyRun verify_contract := fun transcript =>
  Solanalib.Contracts.Model.returnsOf (verify_execute transcript)

/-- This reference relation describes the concrete Lean verifier on every input. -/
theorem verify_reference :
    Solanalib.Contracts.Model.FamilyReference verify_contract verify_run := by
  intro transcript before args outcome _ execution
  cases outcome with
  | returned value after => exact execution
  | unwound reason _ => cases reason
  | terminated reason => cases reason

/-- The unit-state transcript sample returns 64 zero bytes for every challenge. -/
abbrev verify_sample : SigmaTranscript := SigmaContracts.sampleTranscript

/-- Identity points and zero proof fields supply a sample without imposing source guards. -/
def verify_sample_args : VerifyArgs :=
  ⟨SigmaContracts.sampleGenerators,
    ⟨Sigma.compressedIdentity, Sigma.compressedIdentity, Sigma.compressedIdentity,
      Scalar.ZERO, Scalar.ZERO, Scalar.ZERO⟩,
    ⟨RistrettoPoint.identity, RistrettoPoint.identity,
      RistrettoPoint.identity, RistrettoPoint.identity⟩⟩

/-- The registered family has an inhabited unrestricted precondition. -/
theorem verify_satisfiable :
    Solanalib.Contracts.Model.FamilySatisfiable verify_contract verify_sample :=
  ⟨(), verify_sample_args, True.intro⟩

/-- The concrete sample has a finite returned execution of the exact verifier. -/
theorem verify_has_execution :
    Solanalib.Contracts.Model.FamilyHasExecution verify_contract verify_run verify_sample :=
  ⟨(), verify_sample_args,
    .returned (verify_execute verify_sample () verify_sample_args).1
      (verify_execute verify_sample () verify_sample_args).2, True.intro, rfl⟩

end CiphertextCommitmentEqualityProof

namespace CiphertextCiphertextEqualityProof

/-- All constructed generators, proof fields and source public inputs. -/
structure VerifyArgs where
  generators : SigmaGenerators
  proof : CiphertextCiphertextEqualityProof
  input : Input

/-- The full direct ciphertext–ciphertext verifier in the shared execution signature. -/
def verify_execute : SigmaContracts.Execute VerifyArgs EqualityProofVerificationError :=
  fun transcript state args =>
    verifyDirect transcript args.generators args.proof args.input state

/-- The exact return and transcript state for every supplied transcript provider. -/
def verify_contract : Solanalib.Contracts.Model.Family where
  Index := SigmaTranscript
  State := fun transcript => transcript.State
  Args := fun _ => VerifyArgs
  Value := fun _ => Except EqualityProofVerificationError Unit
  Unwind := fun _ => Empty
  Terminal := fun _ => Empty
  contract := fun transcript => Solanalib.Contracts.Model.returning (fun _ _ => True)
    (fun before args value after => verify_execute transcript before args = (value, after))

/-- Finite returned executions of the direct source port. -/
def verify_run : Solanalib.Contracts.Model.FamilyRun verify_contract := fun transcript =>
  Solanalib.Contracts.Model.returnsOf (verify_execute transcript)

/-- This reference relation describes the concrete Lean verifier on every input. -/
theorem verify_reference :
    Solanalib.Contracts.Model.FamilyReference verify_contract verify_run := by
  intro transcript before args outcome _ execution
  cases outcome with
  | returned value after => exact execution
  | unwound reason _ => cases reason
  | terminated reason => cases reason

/-- The unit-state transcript sample returns 64 zero bytes for every challenge. -/
abbrev verify_sample : SigmaTranscript := SigmaContracts.sampleTranscript

/-- Identity points and zero proof fields supply a sample without imposing source guards. -/
def verify_sample_args : VerifyArgs :=
  ⟨SigmaContracts.sampleGenerators,
    ⟨Sigma.compressedIdentity, Sigma.compressedIdentity, Sigma.compressedIdentity,
      Sigma.compressedIdentity, Scalar.ZERO, Scalar.ZERO, Scalar.ZERO⟩,
    ⟨RistrettoPoint.identity, RistrettoPoint.identity, RistrettoPoint.identity,
      RistrettoPoint.identity, RistrettoPoint.identity, RistrettoPoint.identity⟩⟩

/-- The registered family has an inhabited unrestricted precondition. -/
theorem verify_satisfiable :
    Solanalib.Contracts.Model.FamilySatisfiable verify_contract verify_sample :=
  ⟨(), verify_sample_args, True.intro⟩

/-- The concrete sample has a finite returned execution of the exact verifier. -/
theorem verify_has_execution :
    Solanalib.Contracts.Model.FamilyHasExecution verify_contract verify_run verify_sample :=
  ⟨(), verify_sample_args,
    .returned (verify_execute verify_sample () verify_sample_args).1
      (verify_execute verify_sample () verify_sample_args).2, True.intro, rfl⟩

end CiphertextCiphertextEqualityProof

namespace GroupedValidity2

/-- Constructed generators, the two-handle proof and all public data. -/
structure VerifyArgs where
  generators : SigmaGenerators
  proof : Proof
  statement : Statement

/-- The outer source verifier includes its public guards and complete context transcript. -/
def verify_execute : SigmaContracts.Execute VerifyArgs ValidityProofVerificationError :=
  fun transcript state args =>
    verify transcript args.generators args.proof args.statement state

/-- The exact return and transcript state for every supplied transcript provider. -/
def verify_contract : Solanalib.Contracts.Model.Family where
  Index := SigmaTranscript
  State := fun transcript => transcript.State
  Args := fun _ => VerifyArgs
  Value := fun _ => Except ValidityProofVerificationError Unit
  Unwind := fun _ => Empty
  Terminal := fun _ => Empty
  contract := fun transcript => Solanalib.Contracts.Model.returning (fun _ _ => True)
    (fun before args value after => verify_execute transcript before args = (value, after))

/-- Finite returned executions of the direct source port. -/
def verify_run : Solanalib.Contracts.Model.FamilyRun verify_contract := fun transcript =>
  Solanalib.Contracts.Model.returnsOf (verify_execute transcript)

/-- This reference relation describes the concrete Lean verifier on every input. -/
theorem verify_reference :
    Solanalib.Contracts.Model.FamilyReference verify_contract verify_run := by
  intro transcript before args outcome _ execution
  cases outcome with
  | returned value after => exact execution
  | unwound reason _ => cases reason
  | terminated reason => cases reason

/-- The unit-state transcript sample returns 64 zero bytes for every challenge. -/
abbrev verify_sample : SigmaTranscript := SigmaContracts.sampleTranscript

/-- Identity points and zero proof fields supply a sample without imposing source guards. -/
def verify_sample_args : VerifyArgs :=
  ⟨SigmaContracts.sampleGenerators,
    ⟨Sigma.compressedIdentity, Sigma.compressedIdentity, Sigma.compressedIdentity,
      Scalar.ZERO, Scalar.ZERO⟩,
    ⟨RistrettoPoint.identity, RistrettoPoint.identity, RistrettoPoint.identity,
      RistrettoPoint.identity, RistrettoPoint.identity⟩⟩

/-- The registered family has an inhabited unrestricted precondition. -/
theorem verify_satisfiable :
    Solanalib.Contracts.Model.FamilySatisfiable verify_contract verify_sample :=
  ⟨(), verify_sample_args, True.intro⟩

/-- The concrete sample has a finite returned execution of the exact verifier. -/
theorem verify_has_execution :
    Solanalib.Contracts.Model.FamilyHasExecution verify_contract verify_run verify_sample :=
  ⟨(), verify_sample_args,
    .returned (verify_execute verify_sample () verify_sample_args).1
      (verify_execute verify_sample () verify_sample_args).2, True.intro, rfl⟩

end GroupedValidity2

namespace GroupedValidity3

/-- Constructed generators, the three-handle proof and all public data. -/
structure VerifyArgs where
  generators : SigmaGenerators
  proof : Proof
  statement : Statement

/-- The outer source verifier includes its public guards and complete context transcript. -/
def verify_execute : SigmaContracts.Execute VerifyArgs ValidityProofVerificationError :=
  fun transcript state args =>
    verify transcript args.generators args.proof args.statement state

/-- The exact return and transcript state for every supplied transcript provider. -/
def verify_contract : Solanalib.Contracts.Model.Family where
  Index := SigmaTranscript
  State := fun transcript => transcript.State
  Args := fun _ => VerifyArgs
  Value := fun _ => Except ValidityProofVerificationError Unit
  Unwind := fun _ => Empty
  Terminal := fun _ => Empty
  contract := fun transcript => Solanalib.Contracts.Model.returning (fun _ _ => True)
    (fun before args value after => verify_execute transcript before args = (value, after))

/-- Finite returned executions of the direct source port. -/
def verify_run : Solanalib.Contracts.Model.FamilyRun verify_contract := fun transcript =>
  Solanalib.Contracts.Model.returnsOf (verify_execute transcript)

/-- This reference relation describes the concrete Lean verifier on every input. -/
theorem verify_reference :
    Solanalib.Contracts.Model.FamilyReference verify_contract verify_run := by
  intro transcript before args outcome _ execution
  cases outcome with
  | returned value after => exact execution
  | unwound reason _ => cases reason
  | terminated reason => cases reason

/-- The unit-state transcript sample returns 64 zero bytes for every challenge. -/
abbrev verify_sample : SigmaTranscript := SigmaContracts.sampleTranscript

/-- Identity points and zero proof fields supply a sample without imposing source guards. -/
def verify_sample_args : VerifyArgs :=
  ⟨SigmaContracts.sampleGenerators,
    ⟨Sigma.compressedIdentity, Sigma.compressedIdentity, Sigma.compressedIdentity,
      Sigma.compressedIdentity, Scalar.ZERO, Scalar.ZERO⟩,
    ⟨RistrettoPoint.identity, RistrettoPoint.identity, RistrettoPoint.identity,
      RistrettoPoint.identity, RistrettoPoint.identity, RistrettoPoint.identity,
      RistrettoPoint.identity⟩⟩

/-- The registered family has an inhabited unrestricted precondition. -/
theorem verify_satisfiable :
    Solanalib.Contracts.Model.FamilySatisfiable verify_contract verify_sample :=
  ⟨(), verify_sample_args, True.intro⟩

/-- The concrete sample has a finite returned execution of the exact verifier. -/
theorem verify_has_execution :
    Solanalib.Contracts.Model.FamilyHasExecution verify_contract verify_run verify_sample :=
  ⟨(), verify_sample_args,
    .returned (verify_execute verify_sample () verify_sample_args).1
      (verify_execute verify_sample () verify_sample_args).2, True.intro, rfl⟩

end GroupedValidity3

namespace BatchedGroupedValidity2

/-- The proof, generators, public keys and both original two-handle ciphertexts. -/
structure VerifyArgs where
  generators : SigmaGenerators
  proof : Proof
  statement : Statement

/-- The full batch verifier includes original-input guards and the source pair combination. -/
def verify_execute : SigmaContracts.Execute VerifyArgs ValidityProofVerificationError :=
  fun transcript state args =>
    verify transcript args.generators args.proof args.statement state

/-- The exact return and transcript state for every supplied transcript provider. -/
def verify_contract : Solanalib.Contracts.Model.Family where
  Index := SigmaTranscript
  State := fun transcript => transcript.State
  Args := fun _ => VerifyArgs
  Value := fun _ => Except ValidityProofVerificationError Unit
  Unwind := fun _ => Empty
  Terminal := fun _ => Empty
  contract := fun transcript => Solanalib.Contracts.Model.returning (fun _ _ => True)
    (fun before args value after => verify_execute transcript before args = (value, after))

/-- Finite returned executions of the direct source port. -/
def verify_run : Solanalib.Contracts.Model.FamilyRun verify_contract := fun transcript =>
  Solanalib.Contracts.Model.returnsOf (verify_execute transcript)

/-- This reference relation describes the concrete Lean verifier on every input. -/
theorem verify_reference :
    Solanalib.Contracts.Model.FamilyReference verify_contract verify_run := by
  intro transcript before args outcome _ execution
  cases outcome with
  | returned value after => exact execution
  | unwound reason _ => cases reason
  | terminated reason => cases reason

/-- The unit-state transcript sample returns 64 zero bytes for every challenge. -/
abbrev verify_sample : SigmaTranscript := SigmaContracts.sampleTranscript

/-- Identity points and zero proof fields supply a sample without imposing source guards. -/
def verify_sample_args : VerifyArgs :=
  ⟨SigmaContracts.sampleGenerators, ⟨GroupedValidity2.verify_sample_args.proof⟩,
    ⟨RistrettoPoint.identity, RistrettoPoint.identity, RistrettoPoint.identity,
      RistrettoPoint.identity, RistrettoPoint.identity, RistrettoPoint.identity,
      RistrettoPoint.identity, RistrettoPoint.identity⟩⟩

/-- The registered family has an inhabited unrestricted precondition. -/
theorem verify_satisfiable :
    Solanalib.Contracts.Model.FamilySatisfiable verify_contract verify_sample :=
  ⟨(), verify_sample_args, True.intro⟩

/-- The concrete sample has a finite returned execution of the exact verifier. -/
theorem verify_has_execution :
    Solanalib.Contracts.Model.FamilyHasExecution verify_contract verify_run verify_sample :=
  ⟨(), verify_sample_args,
    .returned (verify_execute verify_sample () verify_sample_args).1
      (verify_execute verify_sample () verify_sample_args).2, True.intro, rfl⟩

end BatchedGroupedValidity2

namespace BatchedGroupedValidity3

/-- The proof, generators, public keys and both original three-handle ciphertexts. -/
structure VerifyArgs where
  generators : SigmaGenerators
  proof : Proof
  statement : Statement

/-- The full batch verifier includes original-input guards and the source pair combination. -/
def verify_execute : SigmaContracts.Execute VerifyArgs ValidityProofVerificationError :=
  fun transcript state args =>
    verify transcript args.generators args.proof args.statement state

/-- The exact return and transcript state for every supplied transcript provider. -/
def verify_contract : Solanalib.Contracts.Model.Family where
  Index := SigmaTranscript
  State := fun transcript => transcript.State
  Args := fun _ => VerifyArgs
  Value := fun _ => Except ValidityProofVerificationError Unit
  Unwind := fun _ => Empty
  Terminal := fun _ => Empty
  contract := fun transcript => Solanalib.Contracts.Model.returning (fun _ _ => True)
    (fun before args value after => verify_execute transcript before args = (value, after))

/-- Finite returned executions of the direct source port. -/
def verify_run : Solanalib.Contracts.Model.FamilyRun verify_contract := fun transcript =>
  Solanalib.Contracts.Model.returnsOf (verify_execute transcript)

/-- This reference relation describes the concrete Lean verifier on every input. -/
theorem verify_reference :
    Solanalib.Contracts.Model.FamilyReference verify_contract verify_run := by
  intro transcript before args outcome _ execution
  cases outcome with
  | returned value after => exact execution
  | unwound reason _ => cases reason
  | terminated reason => cases reason

/-- The unit-state transcript sample returns 64 zero bytes for every challenge. -/
abbrev verify_sample : SigmaTranscript := SigmaContracts.sampleTranscript

/-- Identity points and zero proof fields supply a sample without imposing source guards. -/
def verify_sample_args : VerifyArgs :=
  ⟨SigmaContracts.sampleGenerators, ⟨GroupedValidity3.verify_sample_args.proof⟩,
    ⟨RistrettoPoint.identity, RistrettoPoint.identity, RistrettoPoint.identity,
      RistrettoPoint.identity, RistrettoPoint.identity, RistrettoPoint.identity,
      RistrettoPoint.identity, RistrettoPoint.identity, RistrettoPoint.identity,
      RistrettoPoint.identity, RistrettoPoint.identity⟩⟩

/-- The registered family has an inhabited unrestricted precondition. -/
theorem verify_satisfiable :
    Solanalib.Contracts.Model.FamilySatisfiable verify_contract verify_sample :=
  ⟨(), verify_sample_args, True.intro⟩

/-- The concrete sample has a finite returned execution of the exact verifier. -/
theorem verify_has_execution :
    Solanalib.Contracts.Model.FamilyHasExecution verify_contract verify_run verify_sample :=
  ⟨(), verify_sample_args,
    .returned (verify_execute verify_sample () verify_sample_args).1
      (verify_execute verify_sample () verify_sample_args).2, True.intro, rfl⟩

end BatchedGroupedValidity3

namespace PercentageWithCapProof

/-- The three commitments, full proof, generators and source `u64` bound. -/
structure VerifyArgs where
  generators : SigmaGenerators
  proof : PercentageWithCapProof
  C_max : RistrettoPoint
  C_delta : RistrettoPoint
  C_claimed : RistrettoPoint
  max_value : UInt64

/-- The full direct percentage verifier includes both subproofs and every source guard. -/
def verify_execute : SigmaContracts.Execute VerifyArgs PercentageWithCapProofVerificationError :=
  fun transcript state args =>
    verifyDirect transcript args.generators args.proof args.C_max args.C_delta
      args.C_claimed args.max_value state

/-- The exact return and transcript state for every supplied transcript provider. -/
def verify_contract : Solanalib.Contracts.Model.Family where
  Index := SigmaTranscript
  State := fun transcript => transcript.State
  Args := fun _ => VerifyArgs
  Value := fun _ => Except PercentageWithCapProofVerificationError Unit
  Unwind := fun _ => Empty
  Terminal := fun _ => Empty
  contract := fun transcript => Solanalib.Contracts.Model.returning (fun _ _ => True)
    (fun before args value after => verify_execute transcript before args = (value, after))

/-- Finite returned executions of the direct source port. -/
def verify_run : Solanalib.Contracts.Model.FamilyRun verify_contract := fun transcript =>
  Solanalib.Contracts.Model.returnsOf (verify_execute transcript)

/-- This reference relation describes the concrete Lean verifier on every input. -/
theorem verify_reference :
    Solanalib.Contracts.Model.FamilyReference verify_contract verify_run := by
  intro transcript before args outcome _ execution
  cases outcome with
  | returned value after => exact execution
  | unwound reason _ => cases reason
  | terminated reason => cases reason

/-- The unit-state transcript sample returns 64 zero bytes for every challenge. -/
abbrev verify_sample : SigmaTranscript := SigmaContracts.sampleTranscript

/-- Identity points and zero proof fields supply a sample without imposing source guards. -/
def verify_sample_args : VerifyArgs :=
  ⟨SigmaContracts.sampleGenerators,
    ⟨⟨Sigma.compressedIdentity, Scalar.ZERO, Scalar.ZERO⟩,
      ⟨Sigma.compressedIdentity, Sigma.compressedIdentity, Scalar.ZERO, Scalar.ZERO, Scalar.ZERO⟩⟩,
    RistrettoPoint.identity, RistrettoPoint.identity, RistrettoPoint.identity, 0⟩

/-- The registered family has an inhabited unrestricted precondition. -/
theorem verify_satisfiable :
    Solanalib.Contracts.Model.FamilySatisfiable verify_contract verify_sample :=
  ⟨(), verify_sample_args, True.intro⟩

/-- The concrete sample has a finite returned execution of the exact verifier. -/
theorem verify_has_execution :
    Solanalib.Contracts.Model.FamilyHasExecution verify_contract verify_run verify_sample :=
  ⟨(), verify_sample_args,
    .returned (verify_execute verify_sample () verify_sample_args).1
      (verify_execute verify_sample () verify_sample_args).2, True.intro, rfl⟩

end PercentageWithCapProof

end Solanalib.Specs.SolanaZkSdk
