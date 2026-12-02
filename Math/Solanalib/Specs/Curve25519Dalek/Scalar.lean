module

public import Solanalib.Specs.Curve25519Dalek.Scalar52

@[expose] public section

/-!
# Dalek scalar values

The 32-byte representation and serial u64 operations follow curve25519-dalek 4.1.3.
Canonical decoding is kept separate from arbitrary stored bytes. Arithmetic calls the concrete
five-limb Montgomery implementation. No field interpretation or Rust equivalence is assumed.
See `source-notes/functional-zk-verifiers.md` and `licenses/curve25519-dalek.txt`.
-/

namespace Solanalib.Specs.Curve25519Dalek.Scalar

/-- The stored byte representation of Rust `Scalar`. -/
structure Value where
  /-- Little-endian bytes; constructing this record alone does not prove canonicality. -/
  bytes : Vector UInt8 32
  deriving Repr

/-- Scalar equality observes bytes, independently of vector length proofs. -/
theorem Value.eq_iff_bytes (a b : Value) : a = b ↔ a.bytes.toList = b.bytes.toList := by
  constructor
  · intro equal
    cases equal
    rfl
  · intro equal
    have same := Vector.toList_inj.mp equal
    cases a
    cases b
    cases same
    rfl

/-- Bytewise scalar equality, with no computation on dependent vector size proofs. -/
instance : DecidableEq Value := fun a b =>
  decidable_of_iff (a.bytes.toList = b.bytes.toList) (Value.eq_iff_bytes a b).symm

/-- `Scalar::ZERO`. -/
def ZERO : Value := ⟨Vector.replicate 32 0⟩

/-- `Scalar::ONE`. -/
def ONE : Value := ⟨(Vector.replicate 32 0).set 0 1⟩

/-- `Scalar::unpack`, using the selected serial u64 backend. -/
def unpack (a : Value) : Scalar52 := Scalar52.from_bytes a.bytes

/-- `UnpackedScalar::pack`. -/
def pack (a : Scalar52) : Value := ⟨a.as_bytes⟩

/-- `Scalar::reduce`, preserving the multiply-by-`R` then reduce sequence. -/
def reduce (a : Value) : Value :=
  pack (Scalar52.montgomery_reduce (Scalar52.mul_internal (unpack a) Scalar52.R))

/-- Canonicality is defined by the source reduction and byte comparison. -/
def Value.WF (a : Value) : Prop := a.bytes[31].toNat < 128 ∧ reduce a = a

/-- `Scalar::from_bytes_mod_order`. -/
def from_bytes_mod_order (bytes : Vector UInt8 32) : Value := reduce ⟨bytes⟩

/-- `Scalar::from_bytes_mod_order_wide`. -/
def from_bytes_mod_order_wide (bytes : Vector UInt8 64) : Value :=
  pack (Scalar52.from_bytes_wide bytes)

/-- `Scalar::from_canonical_bytes`, including the independent high-bit check. -/
def from_canonical_bytes (bytes : Vector UInt8 32) : Option Value :=
  let a : Value := ⟨bytes⟩
  if bytes[31].toNat < 128 ∧ reduce a = a then some a else none

/-- Scalar addition through the source unpacked implementation. -/
def add (a b : Value) : Value := pack (Scalar52.add (unpack a) (unpack b))

/-- Scalar subtraction through the source unpacked implementation. -/
def sub (a b : Value) : Value := pack (Scalar52.sub (unpack a) (unpack b))

/-- Scalar multiplication through the source unpacked implementation. -/
def mul (a b : Value) : Value := pack (Scalar52.mul (unpack a) (unpack b))

/-- `Neg::neg` for `Scalar`, including reduction before subtraction from zero. -/
def neg (a : Value) : Value :=
  let reduced := Scalar52.montgomery_reduce (Scalar52.mul_internal (unpack a) Scalar52.R)
  pack (Scalar52.sub Scalar52.ZERO reduced)

/-- Successful decoding supplies both source canonicality checks. -/
theorem wf_of_from_canonical_bytes {bytes : Vector UInt8 32} {a : Value}
    (decoded : from_canonical_bytes bytes = some a) : a.WF := by
  dsimp only [from_canonical_bytes] at decoded
  split at decoded
  · cases decoded
    assumption
  · contradiction

/-- Every value satisfying the two source checks is accepted by canonical decoding. -/
theorem from_canonical_bytes_eq_some (a : Value) (valid : a.WF) :
    from_canonical_bytes a.bytes = some a := by
  cases a
  dsimp only [from_canonical_bytes, Value.WF] at valid ⊢
  split
  · rfl
  · contradiction

end Solanalib.Specs.Curve25519Dalek.Scalar
