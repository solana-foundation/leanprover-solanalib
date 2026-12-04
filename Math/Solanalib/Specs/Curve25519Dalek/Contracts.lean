module

public import Solanalib.Contracts
public import Solanalib.Specs.Curve25519Dalek.Scalar

@[expose] public section

/-!
# Contracts for the concrete scalar slice

These contracts expose the results of the source-shaped pure implementation. Their reference
witnesses concern Lean execution; general modular-arithmetic correctness and correspondence with
Rust remain separate obligations. See `source-notes/functional-zk-verifiers.md`.
-/

namespace Solanalib.Specs.Curve25519Dalek.Scalar

/-- The returned-value contract for the concrete `from_bytes_mod_order` implementation. -/
def from_bytes_mod_order_contract : Solanalib.Contracts.Model Unit (Vector UInt8 32) (Value) :=
  Solanalib.Contracts.Model.returning (fun _ _ => True)
    (fun before args value after => value = from_bytes_mod_order args ∧ after = before)

/-- The pure reference execution for `from_bytes_mod_order`. -/
def from_bytes_mod_order_run (before : Unit) (args : Vector UInt8 32) : (Value) × Unit :=
  (from_bytes_mod_order args, before)

/-- The concrete reference satisfies its returned-value contract. -/
theorem from_bytes_mod_order_reference :
    from_bytes_mod_order_contract.RealizedBy from_bytes_mod_order_run := by
  intro before args _
  exact ⟨rfl, rfl⟩

/-- An explicit argument witnesses a satisfiable precondition. -/
theorem from_bytes_mod_order_satisfiable : from_bytes_mod_order_contract.Satisfiable :=
  ⟨(), Vector.replicate 32 0, True.intro⟩

/-- The returned-value contract for the concrete `from_bytes_mod_order_wide` implementation. -/
def from_bytes_mod_order_wide_contract : Solanalib.Contracts.Model Unit (Vector UInt8 64) (Value) :=
  Solanalib.Contracts.Model.returning (fun _ _ => True)
    (fun before args value after => value = from_bytes_mod_order_wide args ∧ after = before)

/-- The pure reference execution for `from_bytes_mod_order_wide`. -/
def from_bytes_mod_order_wide_run (before : Unit) (args : Vector UInt8 64) : (Value) × Unit :=
  (from_bytes_mod_order_wide args, before)

/-- The concrete reference satisfies its returned-value contract. -/
theorem from_bytes_mod_order_wide_reference :
    from_bytes_mod_order_wide_contract.RealizedBy from_bytes_mod_order_wide_run := by
  intro before args _
  exact ⟨rfl, rfl⟩

/-- An explicit argument witnesses a satisfiable precondition. -/
theorem from_bytes_mod_order_wide_satisfiable : from_bytes_mod_order_wide_contract.Satisfiable :=
  ⟨(), Vector.replicate 64 0, True.intro⟩

/-- The returned-value contract for the concrete `from_canonical_bytes` implementation. -/
def from_canonical_bytes_contract :
    Solanalib.Contracts.Model Unit (Vector UInt8 32) (Option Value) :=
  Solanalib.Contracts.Model.returning (fun _ _ => True)
    (fun before args value after => value = from_canonical_bytes args ∧ after = before)

/-- The pure reference execution for `from_canonical_bytes`. -/
def from_canonical_bytes_run (before : Unit) (args : Vector UInt8 32) : (Option Value) × Unit :=
  (from_canonical_bytes args, before)

/-- The concrete reference satisfies its returned-value contract. -/
theorem from_canonical_bytes_reference :
    from_canonical_bytes_contract.RealizedBy from_canonical_bytes_run := by
  intro before args _
  exact ⟨rfl, rfl⟩

/-- An explicit argument witnesses a satisfiable precondition. -/
theorem from_canonical_bytes_satisfiable : from_canonical_bytes_contract.Satisfiable :=
  ⟨(), Vector.replicate 32 0, True.intro⟩

/-- The returned-value contract for the concrete `add` implementation. -/
def add_contract : Solanalib.Contracts.Model Unit (Value × Value) (Value) :=
  Solanalib.Contracts.Model.returning (fun _ _ => True)
    (fun before args value after => value = add args.1 args.2 ∧ after = before)

/-- The pure reference execution for `add`. -/
def add_run (before : Unit) (args : Value × Value) : (Value) × Unit :=
  (add args.1 args.2, before)

/-- The concrete reference satisfies its returned-value contract. -/
theorem add_reference : add_contract.RealizedBy add_run := by
  intro before args _
  exact ⟨rfl, rfl⟩

/-- An explicit argument witnesses a satisfiable precondition. -/
theorem add_satisfiable : add_contract.Satisfiable :=
  ⟨(), (ZERO, ONE), True.intro⟩

/-- The returned-value contract for the concrete `sub` implementation. -/
def sub_contract : Solanalib.Contracts.Model Unit (Value × Value) (Value) :=
  Solanalib.Contracts.Model.returning (fun _ _ => True)
    (fun before args value after => value = sub args.1 args.2 ∧ after = before)

/-- The pure reference execution for `sub`. -/
def sub_run (before : Unit) (args : Value × Value) : (Value) × Unit :=
  (sub args.1 args.2, before)

/-- The concrete reference satisfies its returned-value contract. -/
theorem sub_reference : sub_contract.RealizedBy sub_run := by
  intro before args _
  exact ⟨rfl, rfl⟩

/-- An explicit argument witnesses a satisfiable precondition. -/
theorem sub_satisfiable : sub_contract.Satisfiable :=
  ⟨(), (ZERO, ONE), True.intro⟩

/-- The returned-value contract for the concrete `mul` implementation. -/
def mul_contract : Solanalib.Contracts.Model Unit (Value × Value) (Value) :=
  Solanalib.Contracts.Model.returning (fun _ _ => True)
    (fun before args value after => value = mul args.1 args.2 ∧ after = before)

/-- The pure reference execution for `mul`. -/
def mul_run (before : Unit) (args : Value × Value) : (Value) × Unit :=
  (mul args.1 args.2, before)

/-- The concrete reference satisfies its returned-value contract. -/
theorem mul_reference : mul_contract.RealizedBy mul_run := by
  intro before args _
  exact ⟨rfl, rfl⟩

/-- An explicit argument witnesses a satisfiable precondition. -/
theorem mul_satisfiable : mul_contract.Satisfiable :=
  ⟨(), (ONE, ONE), True.intro⟩

/-- The returned-value contract for the concrete `neg` implementation. -/
def neg_contract : Solanalib.Contracts.Model Unit (Value) (Value) :=
  Solanalib.Contracts.Model.returning (fun _ _ => True)
    (fun before args value after => value = neg args ∧ after = before)

/-- The pure reference execution for `neg`. -/
def neg_run (before : Unit) (args : Value) : (Value) × Unit :=
  (neg args, before)

/-- The concrete reference satisfies its returned-value contract. -/
theorem neg_reference : neg_contract.RealizedBy neg_run := by
  intro before args _
  exact ⟨rfl, rfl⟩

/-- An explicit argument witnesses a satisfiable precondition. -/
theorem neg_satisfiable : neg_contract.Satisfiable :=
  ⟨(), ONE, True.intro⟩

end Solanalib.Specs.Curve25519Dalek.Scalar
