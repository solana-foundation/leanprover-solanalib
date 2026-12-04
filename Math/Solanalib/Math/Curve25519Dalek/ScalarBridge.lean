import Solanalib.Math.Curve25519Dalek.Basic
import Solanalib.Specs.Curve25519Dalek.Scalar

/-!
# Interpretation of the direct Dalek scalar implementation

The radix interpretations and convolution argument adapt the existing Dalek scalar development
to the direct Lean representation. The integer and field interpretations use the same certified
order `L`. `ScalarMontgomery`, `ScalarBytes` and `ScalarReduction` build on this bridge to
prove the direct Montgomery reduction, packing, byte reduction and negation operations.
See `Math/README.md` for the original sources and remaining obligations.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek

/-- Interpret the five direct `Scalar52` limbs in radix `2^52`. -/
def Scalar52_as_Nat (value : Scalar52) : Nat :=
  ∑ i : Fin 5, 2^(52 * i.val) * value.limbs[i]

/-- Interpret the nine convolution coefficients in the same radix. -/
def Scalar52_wide_as_Nat (value : Vector Nat 9) : Nat :=
  ∑ i : Fin 9, 2^(52 * i.val) * value[i]

/-- Interpret scalar bytes in little-endian order, before reduction modulo `L`. -/
def scalarBytesNat (value : Scalar.Value) : Nat :=
  ∑ i : Fin 32, 2^(8 * i.val) * value.bytes[i].toNat

/-- The fixed field interpretation used by the existing Dalek protocol mathematics. -/
def scalarToField (value : Scalar.Value) : ZMod L := scalarBytesNat value

/-- The concrete source limb constant and the certified mathematical group order coincide. -/
theorem scalar52_order_eq : Scalar52_as_Nat Scalar52.L = L := by
  decide +kernel

set_option exponentiation.threshold 520 in
/-- The source `RR` limbs represent the same Montgomery radix squared, modulo `L`. -/
theorem scalar52_rr_eq : Scalar52_as_Nat Scalar52.RR = R^2 % L := by
  decide +kernel

/-- The source `R` limbs represent the mathematical Montgomery radix, modulo `L`. -/
theorem scalar52_r_eq : Scalar52_as_Nat Scalar52.R = R % L := by
  decide +kernel

set_option exponentiation.threshold 260 in
/-- The existing radix bound holds for the new representation. -/
theorem scalar52_value_bounded (value : Scalar52) (bounded : value.WF) :
    Scalar52_as_Nat value < R := by
  have h0 := bounded 0
  have h1 := bounded 1
  have h2 := bounded 2
  have h3 := bounded 3
  have h4 := bounded 4
  simp only [Scalar52_as_Nat, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
    Finset.univ_eq_empty, Finset.sum_empty] at *
  norm_num [R] at *
  omega

private theorem word_eq_of_limb_bound {value : Nat} (bounded : value < 2^62) :
    Scalar52.word value = value :=
  Nat.mod_eq_of_lt (by omega)

set_option exponentiation.threshold 416 in
/-- The direct nine-coefficient multiplication is exact integer multiplication when each
input limb has at most 62 bits. This is the original Dalek convolution argument, with explicit
word truncations discharged before the ring identity. It does not prove Montgomery reduction. -/
theorem scalar52_mul_internal_value (a b : Scalar52)
    (ha : ∀ i : Fin 5, a.limbs[i] < 2^62) (hb : ∀ i : Fin 5, b.limbs[i] < 2^62) :
    Scalar52_wide_as_Nat (Scalar52.mul_internal a b) =
      Scalar52_as_Nat a * Scalar52_as_Nat b := by
  have products (i j : Fin 5) : a.limbs[i] * b.limbs[j] < 2^124 := by
    have bound := Nat.mul_lt_mul_of_lt_of_lt (ha i) (hb j)
    norm_num at bound ⊢
    exact bound
  have h00 := products 0 0; have h01 := products 0 1; have h02 := products 0 2
  have h03 := products 0 3; have h04 := products 0 4; have h10 := products 1 0
  have h11 := products 1 1; have h12 := products 1 2; have h13 := products 1 3
  have h14 := products 1 4; have h20 := products 2 0; have h21 := products 2 1
  have h22 := products 2 2; have h23 := products 2 3; have h24 := products 2 4
  have h30 := products 3 0; have h31 := products 3 1; have h32 := products 3 2
  have h33 := products 3 3; have h34 := products 3 4; have h40 := products 4 0
  have h41 := products 4 1; have h42 := products 4 2; have h43 := products 4 3
  have h44 := products 4 4
  simp only [Scalar52_wide_as_Nat, Scalar52_as_Nat, Scalar52.mul_internal,
    Scalar52.product, word_eq_of_limb_bound (ha _), word_eq_of_limb_bound (hb _),
    Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ, Finset.univ_eq_empty, Finset.sum_empty]
  norm_num only [Fin.getElem_fin, Fin.val_zero, Fin.val_succ, Fin.coe_ofNat_eq_mod,
    Vector.getElem_mk,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
    Fin.reduceFinMk, Nat.reduceAdd, Nat.reduceMul] at *
  simp (disch := omega) only [Scalar52.wide, Nat.mod_eq_of_lt]
  ring

/-- Valid 52-bit representations satisfy the wider multiplication bound. -/
theorem scalar52_mul_internal_value_of_wf (a b : Scalar52) (ha : a.WF) (hb : b.WF) :
    Scalar52_wide_as_Nat (Scalar52.mul_internal a b) =
      Scalar52_as_Nat a * Scalar52_as_Nat b :=
  scalar52_mul_internal_value a b (fun i => by have := ha i; omega)
    (fun i => by have := hb i; omega)

end Solanalib.Math.Curve25519Dalek
