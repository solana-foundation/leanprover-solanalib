import Solanalib.Math.Curve25519Dalek.CoordinateAddition
import Solanalib.Specs.Curve25519Dalek.LookupTable

/-!
# Direct radix-sixteen table correctness

The original Dalek proofs of `Window/LookupTable/{From,Select}` and cached-point negation
are adapted to the direct limb structures. The construction invariant follows the seven
source writes; the selection invariant follows every conditional assignment of the scan.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek Edwards

attribute [local irreducible] FieldElement51.mul FieldElement51.square
  FieldElement51.add FieldElement51.sub FieldElement51.negate fieldToField

/-- The cached source identity represents the Edwards group identity. -/
theorem niels_identity_rep : NielsRep ProjectiveNielsPoint.identity 0 := by
  have oneBound := field51_bounded_mono field51_one.1 (show 51 ≤ 54 by decide)
  have zeroBound := field51_bounded_mono field51_zero.1 (show 51 ≤ 54 by decide)
  refine ⟨⟨oneBound, oneBound, oneBound, zeroBound⟩, ?_, ?_, ?_, ?_⟩
  · exact field51_one.2 ▸ one_ne_zero
  · simp only [ProjectiveNielsPoint.identity, field51_one.2, zero_y, zero_x,
      add_zero, mul_one]
  · simp only [ProjectiveNielsPoint.identity, field51_one.2, zero_y, zero_x,
      sub_zero, mul_one]
  · simp only [ProjectiveNielsPoint.identity, field51_zero.2, zero_x, mul_zero,
      zero_mul]

/-- Source cached-point negation represents the group inverse with the same limb bound. -/
theorem niels_negate_rep {a : ProjectiveNielsPoint} {P : Point Ed25519}
    (h : NielsRep a P) : NielsRep a.negate (-P) := by
  have law := field51_negate_value a.T2d h.bounded.2.2.2
  refine ⟨⟨h.bounded.2.1, h.bounded.1, h.bounded.2.2.1,
    field51_bounded_mono law.1 (by decide)⟩, h.z_ne, ?_, ?_, ?_⟩
  · simpa only [ProjectiveNielsPoint.negate, neg_y, neg_x, sub_eq_add_neg]
      using h.minus_eq
  · simpa only [ProjectiveNielsPoint.negate, neg_y, neg_x, sub_neg_eq_add]
      using h.plus_eq
  · simp only [ProjectiveNielsPoint.negate, law.2, h.t_eq, neg_y, neg_x]
    ring

/-- Coordinate-wise conditional assignment returns the selected cached point. -/
theorem niels_conditional_assign_eq (a b : ProjectiveNielsPoint) (choice : Bool) :
    a.conditionalAssign b choice = if choice then b else a := by
  cases choice <;> rfl

/-- The source blanket conditional negation preserves the represented point or its inverse. -/
theorem niels_conditional_negate_rep {a : ProjectiveNielsPoint} {P : Point Ed25519}
    (h : NielsRep a P) (choice : Bool) :
    NielsRep (a.conditionalNegate choice) (if choice then -P else P) := by
  cases choice
  · exact h
  · exact niels_negate_rep h

private theorem fill_rep (a : EdwardsPoint) (initial : LookupTable)
    (P : Point Ed25519) (ha : ExtendedRep a P) (initialRep : NielsRep initial[0] P) :
    ∀ (count : Nat) (bounded : count ≤ 7) (j : Fin 8), j.val ≤ count →
      NielsRep (LookupTable.fill a initial count bounded)[j] ((j.val + 1) • P) := by
  intro count
  induction count with
  | zero =>
    intro _ j hj
    have zero : j = 0 := Fin.ext (by omega)
    subst j
    simpa only [LookupTable.fill, Fin.val_zero, Nat.zero_add, one_nsmul,
      Fin.getElem_fin] using initialRep
  | succ count ih =>
    intro bounded j hj
    let table := LookupTable.fill a initial count (by omega)
    have previous : NielsRep (table[count]'(by omega)) ((count + 1) • P) := by
      simpa only [Fin.getElem_fin] using
        ih (by omega) ⟨count, by omega⟩ (Nat.le_refl count)
    have next := extended_as_niels_rep
      (completed_as_extended_rep (extended_add_niels_rep ha previous))
    have sum : P + (count + 1) • P = (count + 1 + 1) • P := by
      exact (succ_nsmul' P (count + 1)).symm
    rw [sum] at next
    by_cases same : j.val = count + 1
    · simpa only [LookupTable.fill, Fin.getElem_fin, Vector.getElem_set,
        same, ↓reduceIte] using next
    · have earlier := ih (by omega) j (by omega)
      simpa only [LookupTable.fill, Fin.getElem_fin, Vector.getElem_set,
        ite_eq_right (Ne.symm same)] using earlier

/-- Each constructed source entry represents its consecutive positive multiple. -/
theorem lookup_table_from_rep {a : EdwardsPoint} {P : Point Ed25519}
    (ha : ExtendedRep a P) (j : Fin 8) :
    NielsRep (LookupTable.ofPoint a)[j] ((j.val + 1) • P) := by
  apply fill_rep a (Vector.replicate 8 a.as_projective_niels) P ha _ 7
    (by decide) j (by omega)
  simpa only [Vector.getElem_replicate] using extended_as_niels_rep ha

private theorem scan_rep (table : LookupTable) (P : Point Ed25519)
    (entries : ∀ j : Fin 8, NielsRep table[j] ((j.val + 1) • P))
    (magnitude : Nat) : ∀ (count : Nat) (bounded : count ≤ 8),
      NielsRep (LookupTable.scan table magnitude count bounded)
        (if 0 < magnitude ∧ magnitude ≤ count then magnitude • P else 0) := by
  intro count
  induction count with
  | zero =>
    intro _
    have empty : ¬ (0 < magnitude ∧ magnitude ≤ 0) := by omega
    simpa only [LookupTable.scan, empty, ↓reduceIte] using niels_identity_rep
  | succ count ih =>
    intro bounded
    have cast : (count + 1) % 2^16 = count + 1 := Nat.mod_eq_of_lt (by omega)
    rw [LookupTable.scan, cast, niels_conditional_assign_eq]
    by_cases same : magnitude = count + 1
    · subst magnitude
      simp only [beq_self_eq_true, ↓reduceIte, Nat.zero_lt_succ, Nat.le_refl, and_self]
      simpa only [Fin.getElem_fin] using entries ⟨count, by omega⟩
    · have choice : (magnitude == count + 1) = false := beq_eq_false_iff_ne.mpr same
      have condition : (0 < magnitude ∧ magnitude ≤ count + 1) ↔
          (0 < magnitude ∧ magnitude ≤ count) := by omega
      rw [choice]
      simpa only [Bool.false_eq_true, ↓reduceIte, condition] using ih (by omega)

/-- The widened source shift/XOR and casts compute magnitude and sign for every radix digit. -/
theorem lookup_table_digit_parts (digit : Int) (lo : -8 ≤ digit) (hi : digit ≤ 8) :
    LookupTable.digitParts digit = (digit.natAbs, decide (digit < 0)) := by
  interval_cases digit <;> decide +kernel

/-- The full source scan and cached negation select the signed group multiple. -/
theorem lookup_table_select_rep {a : EdwardsPoint} {P : Point Ed25519}
    (ha : ExtendedRep a P) (digit : Int) (lo : -8 ≤ digit) (hi : digit ≤ 8) :
    NielsRep ((LookupTable.ofPoint a).select digit) (digit • P) := by
  have scanned := scan_rep (LookupTable.ofPoint a) P (lookup_table_from_rep ha)
    digit.natAbs 8 (by decide)
  have bound : digit.natAbs ≤ 8 := by omega
  have unsigned : NielsRep
      (LookupTable.scan (LookupTable.ofPoint a) digit.natAbs 8 (by decide))
      (digit.natAbs • P) := by
    by_cases zero : digit.natAbs = 0
    · simpa only [zero, Nat.lt_irrefl, false_and, ↓reduceIte, zero_nsmul] using scanned
    · simpa only [show 0 < digit.natAbs by omega, bound, and_self, ↓reduceIte] using scanned
  rw [LookupTable.select, lookup_table_digit_parts digit lo hi]
  have signed := niels_conditional_negate_rep unsigned (decide (digit < 0))
  have value : (if decide (digit < 0) then -(digit.natAbs • P) else digit.natAbs • P) =
      digit • P := by
    by_cases negative : digit < 0
    · simp only [negative, decide_true, ↓reduceIte]
      rw [← natCast_zsmul P digit.natAbs,
        Int.ofNat_natAbs_of_nonpos (le_of_lt negative), neg_zsmul, neg_neg]
    · simp only [negative, decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [← natCast_zsmul P digit.natAbs, Int.natAbs_of_nonneg (by omega)]
  rw [value] at signed
  exact signed

end Solanalib.Math.Curve25519Dalek
