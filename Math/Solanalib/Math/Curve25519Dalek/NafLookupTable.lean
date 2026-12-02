import Solanalib.Math.Curve25519Dalek.CoordinateAddition
import Solanalib.Specs.Curve25519Dalek.NafLookupTable

/-!
# Direct table construction correctness

The induction follows the seven source writes. Each entry is obtained from the previous
entry using the proved direct coordinate operations, with no assumed table or group oracle.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek Edwards

private theorem fill_rep (twice : EdwardsPoint) (initial : NafLookupTable5)
    (P : Point Ed25519) (twiceRep : ExtendedRep twice (P + P))
    (initialRep : NielsRep initial[0] P) :
    ∀ (count : Nat) (bounded : count ≤ 7) (j : Fin 8), j.val ≤ count →
      NielsRep (NafLookupTable5.fill twice initial count bounded)[j]
        ((2 * j.val + 1) • P) := by
  intro count
  induction count with
  | zero =>
    intro _ j hj
    have zero : j = 0 := Fin.ext (by omega)
    subst j
    simpa only [NafLookupTable5.fill, Fin.val_zero, Nat.mul_zero, Nat.zero_add,
      one_nsmul, Fin.getElem_fin] using initialRep
  | succ count ih =>
    intro bounded j hj
    let table := NafLookupTable5.fill twice initial count (by omega)
    have previous : NielsRep (table[count]'(by omega)) ((2 * count + 1) • P) := by
      simpa only [Fin.getElem_fin] using
        ih (by omega) ⟨count, by omega⟩ (Nat.le_refl count)
    have next := extended_as_niels_rep
      (completed_as_extended_rep (extended_add_niels_rep twiceRep previous))
    have sum : P + P + (2 * count + 1) • P = (2 * (count + 1) + 1) • P := by
      rw [show 2 * (count + 1) + 1 = (2 * count + 1) + 2 by omega]
      simp only [add_nsmul, two_nsmul, one_nsmul]
      abel
    rw [sum] at next
    by_cases same : j.val = count + 1
    · simpa only [NafLookupTable5.fill, Fin.getElem_fin, Vector.getElem_set,
        same, ↓reduceIte] using next
    · have earlier := ih (by omega) j (by omega)
      simpa only [NafLookupTable5.fill, Fin.getElem_fin, Vector.getElem_set,
        ite_eq_right (Ne.symm same)] using earlier

/-- Every actual table entry represents its documented odd multiple. -/
theorem naf_table_from_rep {a : EdwardsPoint} {P : Point Ed25519}
    (h : ExtendedRep a P) (j : Fin 8) :
    NielsRep (NafLookupTable5.ofPoint a)[j] ((2 * j.val + 1) • P) := by
  apply fill_rep a.double (Vector.replicate 8 a.as_projective_niels) P
    (extended_double_rep h) _ 7 (by decide) j (by omega)
  simpa only [Vector.getElem_replicate] using extended_as_niels_rep h

/-- Selecting a positive odd digit obtains the corresponding group multiple. -/
theorem naf_table_select_rep {a : EdwardsPoint} {P : Point Ed25519}
    (h : ExtendedRep a P) (x : Nat) (bounded : x < 16) (odd : x % 2 = 1) :
    NielsRep (NafLookupTable5.select (NafLookupTable5.ofPoint a) x) (x • P) := by
  have entry := naf_table_from_rep h ⟨x / 2, by omega⟩
  have index : 2 * (x / 2) + 1 = x := by omega
  rw [NafLookupTable5.select, getElem!_pos _ _ (by omega)]
  simpa only [Fin.getElem_fin, index] using entry

end Solanalib.Math.Curve25519Dalek
