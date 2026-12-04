import Solanalib.Math.Curve25519Dalek.ScalarMontgomery
import Solanalib.Math.Curve25519Dalek.ScalarBytes

/-!
# Reduction and negation of direct Dalek scalars

This adapts the existing reduction proof: unpack the bytes, multiply by the source `R`
constant, apply Montgomery reduction, pack the canonical result, and cancel the radix.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek

set_option exponentiation.threshold 520

/-- Products of source radix digits fit in 104 bits, before summing convolution terms. -/
private theorem limb_product_bound (a b : Scalar52) (ha : a.WF) (hb : b.WF)
    (i j : Fin 5) : Scalar52.product a.limbs[i] b.limbs[j] < 2^104 := by
  rw [scalar52_product_eq _ _ (Nat.lt_trans (ha i) (by decide : 2^52 < 2^64))
    (Nat.lt_trans (hb j) (by decide : 2^52 < 2^64))]
  have bound := Nat.mul_lt_mul_of_lt_of_lt (ha i) (hb j)
  norm_num only [Nat.reducePow, Nat.reduceMul] at bound ⊢
  exact bound

/-- Every convolution coefficient satisfies the input bound of the direct Montgomery theorem. -/
theorem scalar52_mul_internal_bounded (a b : Scalar52) (ha : a.WF) (hb : b.WF) :
    ∀ i : Fin 9, (Scalar52.mul_internal a b)[i] < 2^110 := by
  have h00 := limb_product_bound a b ha hb 0 0
  have h01 := limb_product_bound a b ha hb 0 1
  have h02 := limb_product_bound a b ha hb 0 2
  have h03 := limb_product_bound a b ha hb 0 3
  have h04 := limb_product_bound a b ha hb 0 4
  have h10 := limb_product_bound a b ha hb 1 0
  have h11 := limb_product_bound a b ha hb 1 1
  have h12 := limb_product_bound a b ha hb 1 2
  have h13 := limb_product_bound a b ha hb 1 3
  have h14 := limb_product_bound a b ha hb 1 4
  have h20 := limb_product_bound a b ha hb 2 0
  have h21 := limb_product_bound a b ha hb 2 1
  have h22 := limb_product_bound a b ha hb 2 2
  have h23 := limb_product_bound a b ha hb 2 3
  have h24 := limb_product_bound a b ha hb 2 4
  have h30 := limb_product_bound a b ha hb 3 0
  have h31 := limb_product_bound a b ha hb 3 1
  have h32 := limb_product_bound a b ha hb 3 2
  have h33 := limb_product_bound a b ha hb 3 3
  have h34 := limb_product_bound a b ha hb 3 4
  have h40 := limb_product_bound a b ha hb 4 0
  have h41 := limb_product_bound a b ha hb 4 1
  have h42 := limb_product_bound a b ha hb 4 2
  have h43 := limb_product_bound a b ha hb 4 3
  have h44 := limb_product_bound a b ha hb 4 4
  intro i
  fin_cases i
  all_goals
    dsimp only [Scalar52.mul_internal]
    apply lt_of_le_of_lt (Nat.mod_le _ (2^128))
    omega

/-- Montgomery multiplication returns a canonical value with the expected radix factor. -/
theorem scalar52_montgomery_mul_value (a b : Scalar52) (ha : a.WF) (hb : b.WF)
    (totalBound : Scalar52_as_Nat a * Scalar52_as_Nat b < R * L) :
    Scalar52_as_Nat (Scalar52.montgomery_mul a b) < L ∧
      (Scalar52_as_Nat (Scalar52.montgomery_mul a b) : ZMod L) * (R : ZMod L) =
        (Scalar52_as_Nat a : ZMod L) * (Scalar52_as_Nat b : ZMod L) := by
  have convolution := scalar52_mul_internal_value_of_wf a b ha hb
  have reduced := scalar52_montgomery_reduce_value (Scalar52.mul_internal a b)
    (scalar52_mul_internal_bounded a b ha hb) (by rw [convolution]; exact totalBound)
  simpa only [MontgomeryResult, Scalar52.montgomery_mul, convolution, Nat.cast_mul] using reduced

/-- The Montgomery conversion constants have valid source limb representations. -/
theorem scalar52_r_wf : Scalar52.R.WF := by
  unfold Scalar52.WF
  decide +kernel

/-- The squared Montgomery conversion constant has valid source limbs. -/
theorem scalar52_rr_wf : Scalar52.RR.WF := by
  unfold Scalar52.WF
  decide +kernel

/-- The source conversion constant is canonical modulo the group order. -/
theorem scalar52_r_canonical : Scalar52_as_Nat Scalar52.R < L := by
  rw [scalar52_r_eq]
  exact Nat.mod_lt _ (by decide : 0 < L)

/-- The source squared conversion constant is also canonical modulo the group order. -/
theorem scalar52_rr_canonical : Scalar52_as_Nat Scalar52.RR < L := by
  rw [scalar52_rr_eq]
  exact Nat.mod_lt _ (by decide : 0 < L)

/-- The certified scalar field permits cancellation of the Montgomery radix. -/
theorem scalar_radix_ne_zero : (R : ZMod L) ≠ 0 := by
  decide +kernel

/-- The multiply-by-`R` reduction sequence preserves the scalar field value. -/
theorem scalar52_reduce_value (a : Scalar52) (bounded : a.WF) :
    Scalar52_as_Nat (Scalar52.montgomery_mul a Scalar52.R) < L ∧
      (Scalar52_as_Nat (Scalar52.montgomery_mul a Scalar52.R) : ZMod L) =
        (Scalar52_as_Nat a : ZMod L) := by
  have inputBound := Nat.mul_lt_mul_of_lt_of_lt
    (scalar52_value_bounded a bounded) scalar52_r_canonical
  have law := scalar52_montgomery_mul_value a Scalar52.R bounded scalar52_r_wf inputBound
  refine ⟨law.1, ?_⟩
  have radix : (Scalar52_as_Nat Scalar52.R : ZMod L) = (R : ZMod L) := by
    rw [scalar52_r_eq]
    simp
  rw [radix] at law
  exact mul_right_cancel₀ scalar_radix_ne_zero law.2

/-- The existing scalar interpretation agrees with the general byte interpretation. -/
theorem scalar_bytes_value (a : Scalar.Value) : scalarBytesNat a = bytesNat a.bytes := rfl

/-- Unpacking retains the actual stored scalar integer. -/
theorem scalar_unpack_value (a : Scalar.Value) :
    Scalar52_as_Nat (Scalar.unpack a) = scalarBytesNat a :=
  scalar52_from_bytes_value a.bytes

/-- The direct scalar packing operation preserves a canonical unpacked integer. -/
theorem scalar_pack_value (a : Scalar52) (bounded : a.WF)
    (canonical : Scalar52_as_Nat a < L) : scalarBytesNat (Scalar.pack a) = Scalar52_as_Nat a :=
  scalar52_as_bytes_value_of_canonical a bounded canonical

/-- Reduction on stored bytes returns the canonical representative of the same field value. -/
theorem scalar_reduce_value (a : Scalar.Value) :
    scalarBytesNat (Scalar.reduce a) < L ∧ scalarToField (Scalar.reduce a) = scalarToField a := by
  have unpacked := scalar52_from_bytes_wf a.bytes
  have reduced := scalar52_reduce_value (Scalar.unpack a) unpacked
  have outputBound := Scalar52.montgomery_reduce_wf
    (Scalar52.mul_internal (Scalar.unpack a) Scalar52.R)
  have packed := scalar_pack_value (Scalar52.montgomery_mul (Scalar.unpack a) Scalar52.R)
    outputBound reduced.1
  change scalarBytesNat (Scalar.pack (Scalar52.montgomery_mul (Scalar.unpack a) Scalar52.R)) < L ∧ _
  refine ⟨by rw [packed]; exact reduced.1, ?_⟩
  change (scalarBytesNat (Scalar.pack (Scalar52.montgomery_mul (Scalar.unpack a) Scalar52.R)) :
    ZMod L) = (scalarBytesNat a : ZMod L)
  rw [packed, reduced.2, scalar_unpack_value]

/-- The complete direct negation, including its initial reduction, is field negation. -/
theorem scalar_neg_value (a : Scalar.Value) :
    scalarBytesNat (Scalar.neg a) < L ∧ scalarToField (Scalar.neg a) = -scalarToField a := by
  let reduced := Scalar52.montgomery_mul (Scalar.unpack a) Scalar52.R
  have reduction := scalar52_reduce_value (Scalar.unpack a) (scalar52_from_bytes_wf a.bytes)
  have bounded : reduced.WF := Scalar52.montgomery_reduce_wf _
  have zeroBounded : Scalar52.ZERO.WF := by unfold Scalar52.WF; decide +kernel
  have zeroValue : Scalar52_as_Nat Scalar52.ZERO = 0 := by decide +kernel
  have difference := scalar52_sub_value_of_canonical Scalar52.ZERO reduced zeroBounded bounded
    (by rw [zeroValue]; decide) reduction.1
  have packed := scalar_pack_value (Scalar52.sub Scalar52.ZERO reduced)
    (Scalar52.sub_wf _ _) difference.1
  change scalarBytesNat (Scalar.pack (Scalar52.sub Scalar52.ZERO reduced)) < L ∧ _
  refine ⟨by rw [packed]; exact difference.1, ?_⟩
  change (scalarBytesNat (Scalar.pack (Scalar52.sub Scalar52.ZERO reduced)) : ZMod L) =
    -scalarToField a
  rw [packed, difference.2, zeroValue, Nat.cast_zero, zero_sub, reduction.2,
    scalar_unpack_value]
  rfl

/-- The literal scalar one has the same field meaning used by the verifier mathematics. -/
theorem scalar_one_value : scalarToField Scalar.ONE = 1 := by decide +kernel

/-- Equal scalar integers imply equality of their stored byte representations. -/
theorem scalar_value_injective : Function.Injective scalarBytesNat := by
  intro a b equal
  have bytesEqual := bytesNat_injective equal
  cases a
  cases b
  cases bytesEqual
  rfl

/-- The final byte of a canonical scalar has its source-required high bit clear. -/
theorem scalar_high_bit_clear (a : Scalar.Value) (canonical : scalarBytesNat a < L) :
    (a.bytes[31]'(by decide)).toNat < 128 := by
  have lastDigit := bytesNat_term_le a.bytes ⟨31, by decide⟩
  change 2^248 * (a.bytes[31]'(by decide)).toNat ≤ scalarBytesNat a at lastDigit
  dsimp only [L] at canonical
  omega

/-- The two executable source checks are equivalent to the usual canonical integer bound. -/
theorem scalar_wf_iff_canonical (a : Scalar.Value) : a.WF ↔ scalarBytesNat a < L := by
  constructor
  · intro valid
    have bound := (scalar_reduce_value a).1
    rwa [valid.2] at bound
  · intro canonical
    refine ⟨scalar_high_bit_clear a canonical, ?_⟩
    apply scalar_value_injective
    have reduced := scalar_reduce_value a
    have residue := (ZMod.natCast_eq_natCast_iff _ _ L).mp reduced.2
    change scalarBytesNat (Scalar.reduce a) % L = scalarBytesNat a % L at residue
    simpa only [Nat.mod_eq_of_lt reduced.1, Nat.mod_eq_of_lt canonical] using residue

/-- Reduction establishes both executable scalar validity checks. -/
theorem scalar_reduce_wf (a : Scalar.Value) : (Scalar.reduce a).WF :=
  (scalar_wf_iff_canonical _).mpr (scalar_reduce_value a).1

/-- Negation supplies a valid scalar, including when the input bytes are not canonical. -/
theorem scalar_neg_wf (a : Scalar.Value) : (Scalar.neg a).WF :=
  (scalar_wf_iff_canonical _).mpr (scalar_neg_value a).1

/-- The source 32-byte constructor returns a valid reduced scalar. -/
theorem scalar_from_bytes_mod_order_wf (bytes : Vector UInt8 32) :
    (Scalar.from_bytes_mod_order bytes).WF := scalar_reduce_wf ⟨bytes⟩

end Solanalib.Math.Curve25519Dalek
