module

public import Solanalib.Specs.Curve25519Dalek.Scalar

@[expose] public section

/-!
# Concrete scalar arithmetic scenarios

These kernel-checked cases compare the limb implementation with independent integer results
at the group order, byte and carry boundaries. They do not establish field laws for all inputs
or equivalence with compiled Rust. See `source-notes/functional-zk-verifiers.md`.
-/

namespace SolanalibTest.Specs.Curve25519Dalek.Scalar

open Solanalib.Specs.Curve25519Dalek

/-- Independent little-endian test encoding, without invoking the implementation under test. -/
def bytesOfNat (n count : Nat) : Vector UInt8 count :=
  ⟨⟨(List.range count).map (fun i => UInt8.ofNat (n / 2^(8 * i)))⟩, by simp⟩

/-- The prime group order from the Dalek source. -/
def order : Nat := 2^252 + 27742317777372353535851937790883648493

/-- A stored scalar fixture, without reducing the chosen integer. -/
def scalarOfNat (n : Nat) : Scalar.Value := ⟨bytesOfNat n 32⟩

/-- Zero is a canonical source scalar. -/
theorem zero_is_canonical : Scalar.from_canonical_bytes (bytesOfNat 0 32) = some Scalar.ZERO := by
  decide +kernel

/-- The largest canonical scalar is accepted. -/
theorem order_minus_one_is_canonical :
    Scalar.from_canonical_bytes (bytesOfNat (order - 1) 32) = some (scalarOfNat (order - 1)) := by
  decide +kernel

/-- The order itself is rejected instead of silently reduced by canonical decoding. -/
theorem order_is_not_canonical :
    Scalar.from_canonical_bytes (bytesOfNat order 32) = none := by
  decide +kernel

/-- A set high bit is rejected by the canonical constructor. -/
theorem high_bit_is_not_canonical :
    Scalar.from_canonical_bytes (bytesOfNat (2^255) 32) = none := by
  decide +kernel

/-- The ordinary constructor accepts all 256 bits and reduces them. -/
theorem full_width_reduction :
    Scalar.from_bytes_mod_order (bytesOfNat (2^256 - 1) 32) =
      scalarOfNat ((2^256 - 1) % order) := by
  decide +kernel

/-- The wide constructor includes the upper half, including bit 511. -/
theorem wide_full_width_reduction :
    Scalar.from_bytes_mod_order_wide (bytesOfNat (2^512 - 1) 64) =
      scalarOfNat ((2^512 - 1) % order) := by
  decide +kernel

/-- A value crossing the 260-bit split tests the low/high Montgomery recombination. -/
theorem wide_split_boundary :
    Scalar.from_bytes_mod_order_wide (bytesOfNat (2^260 + 0x123456789abcdef) 64) =
      scalarOfNat ((2^260 + 0x123456789abcdef) % order) := by
  decide +kernel

/-- The addition carry and final conditional subtraction wrap at the group order. -/
theorem add_wraps_at_order :
    Scalar.add (scalarOfNat (order - 1)) Scalar.ONE = Scalar.ZERO := by
  decide +kernel

/-- Subtraction propagates a borrow through all five limbs. -/
theorem subtract_one_from_zero :
    Scalar.sub Scalar.ZERO Scalar.ONE = scalarOfNat (order - 1) := by
  decide +kernel

/-- Both Montgomery reductions contribute to this multiplication. -/
theorem minus_one_squared :
    Scalar.mul (scalarOfNat (order - 1)) (scalarOfNat (order - 1)) = Scalar.ONE := by
  decide +kernel

/-- Nonuniform values exercise the cross-limb byte joins and convolution coefficients. -/
theorem mixed_limb_product :
    Scalar.mul (scalarOfNat 0x123456789abcdef0123456789abcdef0123456789abcdef)
      (scalarOfNat 0xfedcba9876543210fedcba9876543210fedcba987654321) =
      scalarOfNat ((0x123456789abcdef0123456789abcdef0123456789abcdef *
        0xfedcba9876543210fedcba9876543210fedcba987654321) % order) := by
  decide +kernel

/-- Source negation reduces even an unreduced stored scalar before subtracting. -/
theorem negation_reduces_first :
    Scalar.neg (scalarOfNat (order + 1)) = scalarOfNat (order - 1) := by
  decide +kernel

/-- The selected multiplication is not the identity function on its first argument. -/
theorem multiplication_rejects_wrong_value :
    Scalar.mul (scalarOfNat 7) (scalarOfNat 9) ≠ scalarOfNat 7 := by
  decide +kernel

end SolanalibTest.Specs.Curve25519Dalek.Scalar
