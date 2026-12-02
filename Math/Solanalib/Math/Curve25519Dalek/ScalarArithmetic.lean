import Solanalib.Math.Curve25519Dalek.ScalarBridge

/-!
# Arithmetic laws for the direct scalar implementation

These proofs account for the explicit word truncations and carry chains of the direct
Dalek implementation. They connect that code to the existing certified scalar field.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek

set_option exponentiation.threshold 260

/-- Expand the radix interpretation without changing the stored limbs. -/
theorem scalar52_value_eq (a : Scalar52) :
    Scalar52_as_Nat a = a.limbs[0] + 2^52 * a.limbs[1] + 2^104 * a.limbs[2] +
      2^156 * a.limbs[3] + 2^208 * a.limbs[4] := by
  simp only [Scalar52_as_Nat, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
    Finset.univ_eq_empty, Finset.sum_empty]
  norm_num only [Fin.getElem_fin, Fin.coe_ofNat_eq_mod, Fin.val_zero, Fin.val_succ,
    Fin.reduceFinMk, Nat.reduceAdd, Nat.reduceMul, Nat.reducePow]
  ring

/-- The source encoding of the group order has bounded limbs. -/
theorem scalar52_order_wf : Scalar52.L.WF := by
  unfold Scalar52.WF
  decide +kernel

/-- A source borrow step records underflow in bit 63 and keeps the low radix digit. -/
theorem scalar52_borrowStep_spec (a b previous : Nat)
    (ha : a < 2^52) (hb : b < 2^52) (hp : previous < 2^64) :
    Scalar52.borrowStep a b previous < 2^64 ∧
      Scalar52.borrowStep a b previous / 2^63 ≤ 1 ∧
      Scalar52.low (Scalar52.borrowStep a b previous) + b + previous / 2^63 =
        a + 2^52 * (Scalar52.borrowStep a b previous / 2^63) := by
  dsimp only [Scalar52.borrowStep, Scalar52.word, Scalar52.low]
  omega

/-- A source carry step is exact below the word bound and splits into radix digits. -/
theorem scalar52_carryStep_spec (a b previous : Nat)
    (ha : a < 2^52) (hb : b < 2^52) (hp : previous < 2^53) :
    Scalar52.carryStep a b previous < 2^53 ∧
      Scalar52.low (Scalar52.carryStep a b previous) +
        2^52 * (Scalar52.carryStep a b previous / 2^52) = a + b + previous / 2^52 := by
  dsimp only [Scalar52.carryStep, Scalar52.word, Scalar52.low]
  omega

/-- The final borrow bit selects either zero or the complete source order constant. -/
theorem scalar52_order_mask (borrow : Nat) (bounded : borrow < 2^64)
    (i : Nat) (hi : i < 5) :
    Scalar52.L.limbs[i] &&&
        Scalar52.word (((borrow / 2^63) ^^^ 1) + 2^64 - 1) =
      Scalar52.L.limbs[i] * (borrow / 2^63) := by
  have cases : borrow / 2^63 = 0 ∨ borrow / 2^63 = 1 := by omega
  rcases cases with zero | one
  · rw [zero]
    change Scalar52.L.limbs[i] &&& 0 = Scalar52.L.limbs[i] * 0
    simp
  · rw [one]
    interval_cases i <;> norm_num [Scalar52.L, Scalar52.ofLimbs, Scalar52.word]

private theorem sub_accounting {av bv result underflow carry : Nat}
    (hu : underflow ≤ 1) (bound : result < R)
    (lower : bv ≤ av + L) (upper : av < bv + L)
    (total : result + R * carry + bv = av + (R + L) * underflow) :
    result + bv = av + L * underflow := by
  have cases : underflow = 0 ∨ underflow = 1 := by omega
  rcases cases with zero | one
  · rw [zero] at total ⊢
    dsimp only [L, R] at total lower upper bound ⊢
    omega
  · rw [one] at total ⊢
    dsimp only [L, R] at total lower upper bound ⊢
    omega

private theorem sub_canonical {av bv result borrowed underflow : Nat}
    (hu : underflow ≤ 1) (borrowBound : borrowed < R) (upper : av < bv + L)
    (borrowTotal : borrowed + bv = av + R * underflow)
    (accounting : result + bv = av + L * underflow) : result < L := by
  have cases : underflow = 0 ∨ underflow = 1 := by omega
  rcases cases with zero | one
  · rw [zero] at accounting
    omega
  · rw [one] at accounting borrowTotal
    have smaller : av < bv := by omega
    omega

private theorem sub_field {av bv result underflow : Nat}
    (accounting : result + bv = av + L * underflow) :
    (result : ZMod L) = (av : ZMod L) - (bv : ZMod L) := by
  apply eq_sub_iff_add_eq.mpr
  have fieldEquation := congrArg (fun n : Nat => (n : ZMod L)) accounting
  simpa only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero] using
    fieldEquation

/-- The source subtraction computes the field difference and a canonical result when
the integer difference lies between `-L` and `L`. This covers both subtraction of canonical
scalars and the final conditional subtraction in Montgomery reduction. -/
theorem scalar52_sub_value (a b : Scalar52) (ha : a.WF) (hb : b.WF)
    (lower : Scalar52_as_Nat b ≤ Scalar52_as_Nat a + L)
    (upper : Scalar52_as_Nat a < Scalar52_as_Nat b + L) :
    Scalar52_as_Nat (Scalar52.sub a b) < L ∧
      (Scalar52_as_Nat (Scalar52.sub a b) : ZMod L) =
        (Scalar52_as_Nat a : ZMod L) - (Scalar52_as_Nat b : ZMod L) := by
  generalize hd0 : Scalar52.borrowStep a.limbs[0] b.limbs[0] 0 = d0
  have h0 := scalar52_borrowStep_spec a.limbs[0] b.limbs[0] 0
    (ha 0) (hb 0) (by decide : 0 < 2^64)
  rw [hd0] at h0
  generalize hd1 : Scalar52.borrowStep a.limbs[1] b.limbs[1] d0 = d1
  have h1 := scalar52_borrowStep_spec a.limbs[1] b.limbs[1] d0
    (ha 1) (hb 1) h0.1
  rw [hd1] at h1
  generalize hd2 : Scalar52.borrowStep a.limbs[2] b.limbs[2] d1 = d2
  have h2 := scalar52_borrowStep_spec a.limbs[2] b.limbs[2] d1
    (ha 2) (hb 2) h1.1
  rw [hd2] at h2
  generalize hd3 : Scalar52.borrowStep a.limbs[3] b.limbs[3] d2 = d3
  have h3 := scalar52_borrowStep_spec a.limbs[3] b.limbs[3] d2
    (ha 3) (hb 3) h2.1
  rw [hd3] at h3
  generalize hd4 : Scalar52.borrowStep a.limbs[4] b.limbs[4] d3 = d4
  have h4 := scalar52_borrowStep_spec a.limbs[4] b.limbs[4] d3
    (ha 4) (hb 4) h3.1
  rw [hd4] at h4
  generalize huDef : d4 / 2^63 = u at h4
  have hu : u ≤ 1 := h4.2.1
  have orderBound (i : Fin 5) : Scalar52.L.limbs[i] * u < 2^52 := by
    calc
      Scalar52.L.limbs[i] * u ≤ Scalar52.L.limbs[i] * 1 := Nat.mul_le_mul_left _ hu
      _ < 2^52 := by simpa only [Nat.mul_one] using scalar52_order_wf i
  have digitBound (d : Nat) : Scalar52.low d < 2^52 := Nat.mod_lt _ (by decide)
  generalize hc0 : Scalar52.carryStep (Scalar52.low d0) (Scalar52.L.limbs[0] * u) 0 = c0
  have k0 := scalar52_carryStep_spec (Scalar52.low d0) (Scalar52.L.limbs[0] * u)
    0 (digitBound d0) (orderBound 0)
    (by decide : 0 < 2^53)
  rw [hc0] at k0
  generalize hc1 : Scalar52.carryStep (Scalar52.low d1) (Scalar52.L.limbs[1] * u) c0 = c1
  have k1 := scalar52_carryStep_spec (Scalar52.low d1) (Scalar52.L.limbs[1] * u)
    c0 (digitBound d1) (orderBound 1) k0.1
  rw [hc1] at k1
  generalize hc2 : Scalar52.carryStep (Scalar52.low d2) (Scalar52.L.limbs[2] * u) c1 = c2
  have k2 := scalar52_carryStep_spec (Scalar52.low d2) (Scalar52.L.limbs[2] * u)
    c1 (digitBound d2) (orderBound 2) k1.1
  rw [hc2] at k2
  generalize hc3 : Scalar52.carryStep (Scalar52.low d3) (Scalar52.L.limbs[3] * u) c2 = c3
  have k3 := scalar52_carryStep_spec (Scalar52.low d3) (Scalar52.L.limbs[3] * u)
    c2 (digitBound d3) (orderBound 3) k2.1
  rw [hc3] at k3
  generalize hc4 : Scalar52.carryStep (Scalar52.low d4) (Scalar52.L.limbs[4] * u) c3 = c4
  have k4 := scalar52_carryStep_spec (Scalar52.low d4) (Scalar52.L.limbs[4] * u)
    c3 (digitBound d4) (orderBound 4) k3.1
  rw [hc4] at k4
  have source : Scalar52.sub a b = Scalar52.ofLimbs
      (Scalar52.low c0) (Scalar52.low c1) (Scalar52.low c2)
      (Scalar52.low c3) (Scalar52.low c4) := by
    as_aux_lemma =>
      simp only [Scalar52.sub, hd0, hd1, hd2, hd3, hd4]
      rw [scalar52_order_mask d4 h4.1 0 (by decide),
        scalar52_order_mask d4 h4.1 1 (by decide),
        scalar52_order_mask d4 h4.1 2 (by decide),
        scalar52_order_mask d4 h4.1 3 (by decide),
        scalar52_order_mask d4 h4.1 4 (by decide), huDef, hc0, hc1, hc2, hc3, hc4]
  have total : Scalar52_as_Nat (Scalar52.sub a b) + R * (c4 / 2^52) +
      Scalar52_as_Nat b = Scalar52_as_Nat a + (R + L) * u := by
    as_aux_lemma =>
      clear hd0 hd1 hd2 hd3 hd4 hc0 hc1 hc2 hc3 hc4 orderBound digitBound
      clear lower upper ha hb
      rw [source]
      clear source
      simp only [scalar52_value_eq, Scalar52.ofLimbs, Vector.getElem_mk,
        List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
      norm_num only [Scalar52.L, Scalar52.ofLimbs, Vector.getElem_mk,
        List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ,
        R, L, Nat.reducePow, Nat.reduceAdd] at k0 k1 k2 k3 k4 ⊢
      omega
  have borrowTotal : Scalar52_as_Nat (Scalar52.ofLimbs
      (Scalar52.low d0) (Scalar52.low d1) (Scalar52.low d2)
      (Scalar52.low d3) (Scalar52.low d4)) + Scalar52_as_Nat b =
        Scalar52_as_Nat a + R * u := by
    as_aux_lemma =>
      clear hd0 hd1 hd2 hd3 hd4 hc0 hc1 hc2 hc3 hc4 source total
      clear k0 k1 k2 k3 k4 lower upper ha hb orderBound digitBound
      simp only [scalar52_value_eq, Scalar52.ofLimbs, Vector.getElem_mk,
        List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ, R]
      omega
  have borrowBound := scalar52_value_bounded _ (Scalar52.ofLimbs_low_wf d0 d1 d2 d3 d4)
  have outBound := scalar52_value_bounded _ (Scalar52.sub_wf a b)
  clear hd0 hd1 hd2 hd3 hd4 hc0 hc1 hc2 hc3 hc4 h0 h1 h2 h3 h4 k0 k1 k2 k3 k4
  clear source huDef orderBound digitBound ha hb
  have accounting := sub_accounting
    (av := Scalar52_as_Nat a) (bv := Scalar52_as_Nat b)
    (result := Scalar52_as_Nat (Scalar52.sub a b)) (underflow := u) (carry := c4 / 2^52)
    hu outBound lower upper total
  have canonical := sub_canonical
    (av := Scalar52_as_Nat a) (bv := Scalar52_as_Nat b)
    (result := Scalar52_as_Nat (Scalar52.sub a b)) (underflow := u)
    (borrowed := Scalar52_as_Nat (Scalar52.ofLimbs
      (Scalar52.low d0) (Scalar52.low d1) (Scalar52.low d2)
      (Scalar52.low d3) (Scalar52.low d4)))
    hu borrowBound upper borrowTotal accounting
  exact ⟨canonical, sub_field
    (av := Scalar52_as_Nat a) (bv := Scalar52_as_Nat b)
    (result := Scalar52_as_Nat (Scalar52.sub a b)) (underflow := u) accounting⟩

/-- Canonical scalar inputs satisfy the interval required by the source subtraction. -/
theorem scalar52_sub_value_of_canonical (a b : Scalar52) (ha : a.WF) (hb : b.WF)
    (aCanonical : Scalar52_as_Nat a < L) (bCanonical : Scalar52_as_Nat b < L) :
    Scalar52_as_Nat (Scalar52.sub a b) < L ∧
      (Scalar52_as_Nat (Scalar52.sub a b) : ZMod L) =
        (Scalar52_as_Nat a : ZMod L) - (Scalar52_as_Nat b : ZMod L) :=
  scalar52_sub_value a b ha hb (by omega) (by omega)

/-- One conditional subtraction suffices for an input below twice the group order. -/
theorem scalar52_sub_order_value (a : Scalar52) (ha : a.WF)
    (bounded : Scalar52_as_Nat a < 2 * L) :
    Scalar52_as_Nat (Scalar52.sub a Scalar52.L) < L ∧
      (Scalar52_as_Nat (Scalar52.sub a Scalar52.L) : ZMod L) = (Scalar52_as_Nat a : ZMod L) := by
  have lower : Scalar52_as_Nat Scalar52.L ≤ Scalar52_as_Nat a + L := by
    rw [scalar52_order_eq]
    omega
  have upper : Scalar52_as_Nat a < Scalar52_as_Nat Scalar52.L + L := by
    rw [scalar52_order_eq]
    omega
  simpa only [scalar52_order_eq, ZMod.natCast_self, sub_zero] using
    scalar52_sub_value a Scalar52.L ha scalar52_order_wf lower upper

end Solanalib.Math.Curve25519Dalek
