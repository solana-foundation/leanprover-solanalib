module

public import Solanalib.Specs.SolanaZkSdk.PubkeyValidity

@[expose] public section

/-!
# Pubkey verifier error and transcript scenarios

The point and transcript providers below are test doubles. They expose call ordering and the
MSM arguments, while scalar arithmetic runs the concrete Dalek port. These witnesses do not
verify a real Ristretto proof or identify this transcript trace with Merlin state.
See `source-notes/functional-zk-verifiers.md`.
-/

namespace SolanalibTest.Specs.SolanaZkSdk.PubkeyValidity

open Solanalib.Specs.SolanaZkSdk
open Solanalib.Specs.Curve25519Dalek

local instance : DecidableEq (Except PubkeyValidityProofVerificationError Unit)
  | .ok _, .ok _ => isTrue rfl
  | .error a, .error b => match decEq a b with
    | isTrue equal => isTrue (congrArg Except.error equal)
    | isFalse different => isFalse (fun equal => different (Except.error.inj equal))
  | .ok _, .error _ => isFalse (by intro equal; cases equal)
  | .error _, .ok _ => isFalse (by intro equal; cases equal)

/-- An observable test-provider call. -/
inductive Event where
  | append (label value : List UInt8)
  | challenge (label : List UInt8)
  deriving DecidableEq, Repr

/-- A fixed-width test encoding with a distinguishable first byte. -/
def encoded (first : Nat) : Vector UInt8 32 :=
  (Vector.replicate 32 0).set 0 (UInt8.ofNat first)

/-- The challenge fixture is the unreduced 64-byte integer one. -/
def challengeOne : Vector UInt8 64 := (Vector.replicate 64 0).set 0 1

/-- A test response and compressed commitment; no actual proof is claimed. -/
def proof : PubkeyValidityProof := ⟨encoded 23, ⟨encoded 37⟩⟩

/-- A trace provider with configurable decoding and final algebraic-check results. -/
abbrev backend (decoded : Option Nat) (check : Nat) : PubkeyVerifierBackend where
  Point := Nat
  Transcript := List Event
  compress := encoded
  isIdentity := fun point => point == 0
  decompress := fun _ => decoded
  vartimeMultiscalarMul := fun _ _ => check
  H := 17
  appendMessage := fun transcript label value => transcript ++ [.append label value]
  challengeBytes := fun transcript label => (challengeOne, transcript ++ [.challenge label])

/-- An existing transcript entry detects accidental reset or rollback. -/
def initial : List Event := [.append [99] [42]]

/-- The two source context appends, before either identity guard. -/
def context (point : Nat) : List Event := initial ++
  [.append [112, 117, 98, 107, 101, 121] (encoded point).toList,
   .append [100, 111, 109, 45, 115, 101, 112]
     [112, 117, 98, 107, 101, 121, 45, 112, 114, 111, 111, 102]]

/-- The trace after commitment absorption and challenge generation. -/
def challenged : List Event := context 19 ++
  [.append [89] proof.Y.toList, .challenge [99]]

/-- Identity public keys fail after context absorption, even with another invalid input. -/
theorem identity_key_precedes_identity_commitment :
    PubkeyValidityProof.verify (backend none 0) { proof with Y := encoded 0 } 0 initial =
      (.error ⟨.IdentityPoint⟩, context 0) := by
  decide +kernel

/-- Identity commitments do not get appended and do not consume a challenge. -/
theorem identity_commitment_precedes_decoding :
    PubkeyValidityProof.verify (backend none 0) { proof with Y := encoded 0 } 19 initial =
      (.error ⟨.Transcript .ValidationError⟩, context 19) := by
  decide +kernel

/-- A malformed nonidentity encoding is absorbed and challenged before decompression fails. -/
theorem decompression_failure_keeps_challenge_state :
    PubkeyValidityProof.verify (backend none 0) proof 19 initial =
      (.error ⟨.Deserialization⟩, challenged) := by
  decide +kernel

/-- Decoding failure wins over a nonidentity MSM result. -/
theorem decompression_precedes_algebraic_failure :
    (PubkeyValidityProof.verify (backend none 1) proof 19 initial).1 =
      .error ⟨.Deserialization⟩ := by
  decide +kernel

/-- A failed folded relation retains the same complete transcript as an accepting run. -/
theorem algebraic_failure_keeps_challenge_state :
    PubkeyValidityProof.verify (backend (some 23) 1) proof 19 initial =
      (.error ⟨.AlgebraicRelation⟩, challenged) := by
  decide +kernel

/-- The accepting branch returns unit and the updated transcript. -/
theorem success_keeps_challenge_state :
    PubkeyValidityProof.verify (backend (some 23) 0) proof 19 initial = (.ok (), challenged) := by
  decide +kernel

/-- The independent byte fixture for the scalar `-1`. -/
def minusOne : Scalar.Value :=
  ⟨#v[0xec, 0xd3, 0xf5, 0x5c, 0x1a, 0x63, 0x12, 0x58,
    0xd6, 0x9c, 0xf7, 0xa2, 0xde, 0xf9, 0xde, 0x14,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0x10]⟩

/-- A provider that accepts only the exact source order of scalars and points. -/
abbrev checkingBackend : PubkeyVerifierBackend :=
  { backend (some 23) 1 with vartimeMultiscalarMul := fun scalars points =>
      if scalars.toList = [proof.z, minusOne, minusOne] ∧ points.toList = [17, 19, 23]
      then 0 else 1 }

/-- The call uses `[z, -c, -1]` against `[H, P, Y]`, with concrete reduction and negation. -/
theorem source_msm_arguments :
    PubkeyValidityProof.verify checkingBackend proof 19 initial = (.ok (), challenged) := by
  decide +kernel

/-- Rolling the transcript back on a decoding error would change the returned observation. -/
theorem rollback_is_not_the_error_result :
    PubkeyValidityProof.verify (backend none 0) proof 19 initial ≠
      (.error ⟨.Deserialization⟩, initial) := by
  decide +kernel

/-- The control-flow success scenario has an actual execution with a changed state. -/
theorem successful_scenario_exists : ∃ after : List Event,
    PubkeyValidityProof.verify checkingBackend proof 19 initial = (.ok (), after) ∧
      after ≠ initial := by
  exact ⟨challenged, source_msm_arguments, by decide +kernel⟩

end SolanalibTest.Specs.SolanaZkSdk.PubkeyValidity
