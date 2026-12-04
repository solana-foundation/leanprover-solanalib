import Solanalib.Math.Curve25519Dalek.ScalarReduction
import Solanalib.Specs.Curve25519Dalek.ScalarConstructors

/-!
# Direct Dalek scalar construction from `u64`

The existing constructor specification is replayed for the pure byte buffer: its first
eight bytes reconstruct the complete unsigned integer and the remaining bytes are zero.
Since every `u64` is below the scalar order, source scalar validity follows unconditionally.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek

set_option exponentiation.threshold 260

/-- The exact stored little-endian integer is the source `u64`, with no reduction. -/
theorem scalar_from_u64_bytes_value (value : UInt64) :
    scalarBytesNat (Scalar.from_u64 value) = value.toNat := by
  have bounded := UInt64.toNat_lt value
  simp only [scalarBytesNat, Scalar.from_u64, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
    Finset.univ_eq_empty, Finset.sum_empty]
  norm_num only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, Nat.reduceAdd, Nat.reduceMul,
    Vector.getElem_set, Vector.getElem_replicate, Vector.getElem_ofFn,
    Nat.reduceEqDiff, Nat.reduceLT, ↓reduceIte, UInt8.toNat_ofNat', UInt8.toNat_zero,
    Nat.div_one, Nat.pow_zero, Nat.mul_zero, Nat.zero_add, Nat.add_zero, Nat.one_mul]
  omega

/-- Every source `u64` produces a scalar satisfying both executable validity checks. -/
theorem scalar_from_u64_wf (value : UInt64) : (Scalar.from_u64 value).WF := by
  apply (scalar_wf_iff_canonical _).mpr
  rw [scalar_from_u64_bytes_value]
  exact Nat.lt_trans (UInt64.toNat_lt value) (by decide : 2^64 < L)

/-- The direct constructor has the same field value as the original unsigned integer. -/
theorem scalar_from_u64_value (value : UInt64) :
    scalarToField (Scalar.from_u64 value) = (value.toNat : ZMod L) := by
  unfold scalarToField
  rw [scalar_from_u64_bytes_value]

end Solanalib.Math.Curve25519Dalek
