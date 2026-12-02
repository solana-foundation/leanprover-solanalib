import Solanalib.Math.Curve25519Dalek.ScalarOperations
import Solanalib.Math.Curve25519Dalek.ScalarWideBits

/-!
# The direct 64-byte scalar constructor

The two source Montgomery multiplications, canonical addition and byte packing return
the canonical representative of the complete 512-bit input modulo the scalar order.
The existing Dalek wide-constructor argument is adapted to these proved pure operations.
All byte vectors are accepted by these theorems, including zero and noncanonical inputs.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek

/-- The source wide limb constructor returns a canonical scalar with the input field value. -/
theorem scalar52_from_bytes_wide_value (bytes : Vector UInt8 64) :
    Scalar52_as_Nat (Scalar52.from_bytes_wide bytes) < L ∧
      (Scalar52_as_Nat (Scalar52.from_bytes_wide bytes) : ZMod L) = (bytesNat bytes : ZMod L) := by
  have low := scalar52_reduce_value (scalarWideLo bytes) (scalar_wide_lo_wf bytes)
  have high := scalar52_montgomery_mul_value (scalarWideHi bytes) Scalar52.RR
    (scalar_wide_hi_wf bytes) scalar52_rr_wf
    (Nat.mul_lt_mul_of_lt_of_lt
      (scalar52_value_bounded _ (scalar_wide_hi_wf bytes)) scalar52_rr_canonical)
  have rrField : (Scalar52_as_Nat Scalar52.RR : ZMod L) = (R : ZMod L)^2 := by
    rw [scalar52_rr_eq]
    simp
  have highValue :
      (Scalar52_as_Nat (Scalar52.montgomery_mul (scalarWideHi bytes) Scalar52.RR) : ZMod L) =
        (Scalar52_as_Nat (scalarWideHi bytes) : ZMod L) * (R : ZMod L) := by
    apply mul_right_cancel₀ scalar_radix_ne_zero
    rw [high.2, rrField]
    ring
  have addition := scalar52_add_value
    (Scalar52.montgomery_mul (scalarWideHi bytes) Scalar52.RR)
    (Scalar52.montgomery_mul (scalarWideLo bytes) Scalar52.R)
    (Scalar52.montgomery_reduce_wf _) (Scalar52.montgomery_reduce_wf _)
    high.1 low.1
  rw [scalar52_from_bytes_wide_eq]
  refine ⟨addition.1, ?_⟩
  rw [addition.2, highValue, low.2]
  have split := congrArg (fun n : Nat => (n : ZMod L)) (scalar52_wide_split bytes)
  simpa only [Nat.cast_add, Nat.cast_mul, add_comm] using split

/-- The canonical limb result is exactly the least nonnegative input residue. -/
theorem scalar52_from_bytes_wide_nat (bytes : Vector UInt8 64) :
    Scalar52_as_Nat (Scalar52.from_bytes_wide bytes) = bytesNat bytes % L := by
  have result := scalar52_from_bytes_wide_value bytes
  have residue := (ZMod.natCast_eq_natCast_iff _ _ L).mp result.2
  change Scalar52_as_Nat (Scalar52.from_bytes_wide bytes) % L = bytesNat bytes % L at residue
  simpa only [Nat.mod_eq_of_lt result.1] using residue

/-- Packing the source wide-constructor result preserves its canonical integer bound. -/
theorem scalar_wide_canonical (bytes : Vector UInt8 64) :
    scalarBytesNat (Scalar.from_bytes_mod_order_wide bytes) < L := by
  have result := scalar52_from_bytes_wide_value bytes
  change scalarBytesNat (Scalar.pack (Scalar52.from_bytes_wide bytes)) < L
  rw [scalar_pack_value _ (Scalar52.from_bytes_wide_wf bytes) result.1]
  exact result.1

/-- Every 64-byte input produces a scalar satisfying the actual source validity checks. -/
theorem scalar_wide_wf (bytes : Vector UInt8 64) :
    (Scalar.from_bytes_mod_order_wide bytes).WF :=
  (scalar_wf_iff_canonical _).mpr (scalar_wide_canonical bytes)

/-- The direct wide scalar constructor reduces the whole input modulo the certified order. -/
theorem scalar_wide_value (bytes : Vector UInt8 64) :
    scalarToField (Scalar.from_bytes_mod_order_wide bytes) = (bytesNat bytes : ZMod L) := by
  have result := scalar52_from_bytes_wide_value bytes
  change (scalarBytesNat (Scalar.pack (Scalar52.from_bytes_wide bytes)) : ZMod L) = _
  rw [scalar_pack_value _ (Scalar52.from_bytes_wide_wf bytes) result.1]
  exact result.2

end Solanalib.Math.Curve25519Dalek
