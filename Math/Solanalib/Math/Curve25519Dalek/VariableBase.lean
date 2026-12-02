import Solanalib.Math.Curve25519Dalek.ConstantTimeStraus
import Solanalib.Specs.Curve25519Dalek.VariableBase

/-!
# Direct variable-base multiplication correctness

The source loop starts with its unrolled highest digit and retains completed coordinates
between iterations. The proof uses the same radix-sixteen reconstruction theorem as the
constant-time multiscalar loop, without replacing either routine by the other.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek Edwards

attribute [local irreducible] Scalar.as_radix_16

private theorem variable_base_loop_rep (digits : Scalar.Radix16) (point : EdwardsPoint)
    (P : Point Ed25519) (hp : ExtendedRep point P) (hd : Radix16Digits digits) :
    ∀ (count : Nat) (bounded : count ≤ 63) (t : CompletedPoint) (T : Point Ed25519),
      CompletedRep t T →
      CompletedRep (VariableBase.loop digits (LookupTable.ofPoint point) count bounded t)
        ((16 : Int)^count • T + radix16Prefix digits count • P) := by
  intro count
  induction count with
  | zero =>
    intro _ t T ht
    simpa only [VariableBase.loop, radix16Prefix, Finset.range_zero, Finset.sum_empty,
      pow_zero, one_smul, zero_smul, add_zero] using ht
  | succ count ih =>
    intro bounded t T ht
    have selected := lookup_table_select_rep hp digits[count] (hd ⟨count, by omega⟩).1
      (hd ⟨count, by omega⟩).2
    have doubled := completed_as_extended_rep
      (projective_double4_rep (completed_as_projective_rep ht))
    have next := extended_add_niels_rep doubled selected
    have result := ih (by omega) _ _ next
    have equation :
        (16 : Int)^count • ((16 : Int) • T + digits[count] • P) +
          radix16Prefix digits count • P =
        (16 : Int)^(count + 1) • T + radix16Prefix digits (count + 1) • P := by
      rw [radix16Prefix_succ _ _ (by omega), pow_succ]
      module
    rw [equation] at result
    exact result

/-- Source variable-base multiplication needs only the source scalar high-bit invariant. -/
theorem variable_base_rep_of_bounded (point : EdwardsPoint) (scalar : Scalar.Value)
    (P : Point Ed25519) (hp : ExtendedRep point P)
    (hs : scalarBytesNat scalar < 2^255) :
    ExtendedRep (VariableBase.mul point scalar) ((scalarBytesNat scalar : Int) • P) := by
  obtain ⟨digits_valid, value⟩ := scalar_radix16_value scalar hs
  let digits := Scalar.as_radix_16 scalar
  have first := extended_add_niels_rep extended_identity_rep
    (lookup_table_select_rep hp (digits[63]'(by decide)) (digits_valid ⟨63, by decide⟩).1
      (digits_valid ⟨63, by decide⟩).2)
  simp only [zero_add] at first
  have result := completed_as_extended_rep
    (variable_base_loop_rep digits point P hp digits_valid 63 (by decide) _ _ first)
  have equation : (16 : Int)^63 • ((digits[63]'(by decide)) • P) +
      radix16Prefix digits 63 • P =
      radix16Prefix digits 64 • P := by
    rw [radix16Prefix_succ digits 63 (by decide)]
    module
  rw [equation, radix16Prefix_full, value] at result
  exact result

/-- Canonical scalars satisfy the source variable-base multiplication invariant. -/
theorem variable_base_rep (point : EdwardsPoint) (scalar : Scalar.Value)
    (P : Point Ed25519) (hp : ExtendedRep point P) (hs : scalar.WF) :
    ExtendedRep (VariableBase.mul point scalar) ((scalarBytesNat scalar : Int) • P) := by
  apply variable_base_rep_of_bounded point scalar P hp
  exact lt_trans ((scalar_wf_iff_canonical scalar).mp hs) (by decide : L < 2^255)

end Solanalib.Math.Curve25519Dalek
