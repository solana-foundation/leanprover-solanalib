import Solanalib.Math.Curve25519Dalek.Edwards.Basepoint
import Solanalib.Math.Curve25519Dalek.Edwards.EightTorsion
import Solanalib.Math.Curve25519Dalek.PrimeCerts

/-!
# The order of the Ed25519 point group

`Nat.card (Point Ed25519) = 8 * L`, proved without the Hasse theorem.

The Hasse bound is not in Mathlib, and formalising it means the Frobenius endomorphism and the
degree quadratic form. It is not needed here: the cofactor is `8`, so `8 * L ≈ p`, and the
*trivial* counting bound already separates `8 * L` from the next multiple `16 * L`.

1. `card_le` — at most two points per `y`. Fix `y`; the curve equation gives
   `x² * (a - d·y²) = 1 - y²`, and `a - d·y²` never vanishes because `-d` is not a square, so
   `x²` is determined by `y` and `x` is determined up to sign. No curve theory, just "a quadratic
   has at most two roots", summed over the `p` values of `y`.
2. `eight_mul_L_dvd_card` — `8 * L` divides the order, from an element of order `8` and one of
   order `L`.
3. `card_eq` — `2 * p < 16 * L`, so the only multiple of `8 * L` at or below `2 * p` is `8 * L`.

-/

namespace Solanalib.Math.Curve25519Dalek

namespace Edwards

open Finset

-- Proof-only: used for the cardinality argument below and never evaluated. `Fintype.ofInjective`
-- inverts the injection classically; a computable enumeration would range over `ZMod p × ZMod p`.
noncomputable instance : Fintype (Point Ed25519) :=
  Fintype.ofInjective (fun P : Point Ed25519 => (P.x, P.y))
    (fun _ _ h => Point.ext (congrArg Prod.fst h) (congrArg Prod.snd h))

/-! ## Step 1: at most two points per `y`-coordinate -/

/-- `-d` is not a square: `d` is not a square and `-1` is. -/
theorem neg_d_not_square : ¬ IsSquare (-Ed25519.d) := by
  intro h
  exact d_not_square (by simpa using neg_one_is_square.mul h)

/-- The coefficient of `x²` in the curve equation never vanishes. If `a - d·y² = 0` with `a = -1`
then `-d = (y⁻¹)²`, making `-d` a square. -/
theorem coeff_ne_zero (y : CurveField) : Ed25519.a - Ed25519.d * y^2 ≠ 0 := by
  have ha : Ed25519.a = -1 := rfl
  intro h
  rcases eq_or_ne y 0 with rfl | hy
  · rw [ha] at h; norm_num at h
  · refine neg_d_not_square ⟨y⁻¹, ?_⟩
    have hy2 : y^2 ≠ 0 := pow_ne_zero 2 hy
    field_simp
    rw [ha] at h
    linear_combination h

/-- The curve equation, solved for `x²`. -/
theorem x_sq_mul_coeff (P : Point Ed25519) :
    P.x^2 * (Ed25519.a - Ed25519.d * P.y^2) = 1 - P.y^2 := by
  linear_combination P.on_curve

/-- Two points with the same `y` have the same `x²`. -/
theorem x_sq_eq_of_y_eq {P Q : Point Ed25519} (h : P.y = Q.y) : P.x^2 = Q.x^2 := by
  have hP := x_sq_mul_coeff P
  have hQ := x_sq_mul_coeff Q
  rw [h] at hP
  exact mul_right_cancel₀ (coeff_ne_zero Q.y) (hP.trans hQ.symm)

/-- Two points with the same `y` are equal or negatives. -/
theorem eq_or_eq_neg_of_y_eq {P Q : Point Ed25519} (h : P.y = Q.y) : P = Q ∨ P = -Q := by
  have hx : (P.x - Q.x) * (P.x + Q.x) = 0 := by
    have := x_sq_eq_of_y_eq h
    linear_combination this
  rcases mul_eq_zero.mp hx with h1 | h1
  · exact Or.inl (Point.ext (sub_eq_zero.mp h1) h)
  · exact Or.inr (Point.ext (by rw [neg_x]; exact eq_neg_of_add_eq_zero_left h1)
      (by rw [neg_y]; exact h))

/-- Each `y`-fibre has at most two points. -/
theorem fibre_card_le (y : CurveField) :
    (univ.filter fun P : Point Ed25519 => P.y = y).card ≤ 2 := by
  rcases (univ.filter fun P : Point Ed25519 => P.y = y).eq_empty_or_nonempty with he | ⟨P₀, hP₀⟩
  · simp [he]
  · have hy₀ : P₀.y = y := by simpa using (mem_filter.mp hP₀).2
    have hsub : (univ.filter fun P : Point Ed25519 => P.y = y) ⊆ {P₀, -P₀} := by
      intro P hP
      have hPy : P.y = y := by simpa using (mem_filter.mp hP).2
      rcases eq_or_eq_neg_of_y_eq (hPy.trans hy₀.symm) with h | h
      · simp [h]
      · simp [h]
    exact (card_le_card hsub).trans (card_insert_le _ _ |>.trans (by simp))

/-- **At most `2p` points.** -/
theorem card_le : Fintype.card (Point Ed25519) ≤ 2 * p := by
  have h := card_le_mul_card_image (univ : Finset (Point Ed25519)) 2
    (fun a _ => fibre_card_le a)
  refine h.trans (Nat.mul_le_mul_left 2 ?_)
  calc (univ.image fun P : Point Ed25519 => P.y).card
      ≤ (univ : Finset CurveField).card := card_le_card (subset_univ _)
    _ = p := by simp [CurveField]

/-! ## Step 2: `8 * L` divides the order -/

theorem eightTorsionPoints_four_ne_zero : eightTorsionPoints 4 ≠ 0 := by decide

/-- The eight-torsion generator has order exactly `8`: its order divides `8` and does not divide
`4`, and the divisors of `8` other than `1`, `2` and `4` leave only `8`. -/
theorem addOrderOf_eightTorsionGen : addOrderOf eightTorsionGen = 8 := by
  have hd : addOrderOf eightTorsionGen ∣ 8 :=
    addOrderOf_dvd_of_nsmul_eq_zero eight_nsmul_gen_eq_zero
  have hn : ¬ addOrderOf eightTorsionGen ∣ 4 := fun h =>
    four_nsmul_gen_ne_zero (addOrderOf_dvd_iff_nsmul_eq_zero.mp h)
  have hle : addOrderOf eightTorsionGen ≤ 8 := Nat.le_of_dvd (by norm_num) hd
  interval_cases h : addOrderOf eightTorsionGen <;> simp_all

/-- The basepoint has order exactly `L`: its order divides the prime `L` and is not `1`. -/
theorem addOrderOf_basepoint : addOrderOf basepoint = L := by
  have hL : Nat.Prime L := PrimeCert.prime_L
  have hd : addOrderOf basepoint ∣ L := addOrderOf_dvd_of_nsmul_eq_zero basepoint_order_L
  rcases (Nat.Prime.eq_one_or_self_of_dvd hL _ hd) with h | h
  · exact absurd (AddMonoid.addOrderOf_eq_one_iff.mp h) basepoint_ne_zero
  · exact h

/-- `8 * L` divides the order: an element of order `8`, an element of order `L`, and
`gcd(8, L) = 1`. -/
theorem eight_mul_L_dvd_card : 8 * L ∣ Nat.card (Point Ed25519) := by
  have h8 : (8 : ℕ) ∣ Nat.card (Point Ed25519) := by
    rw [← addOrderOf_eightTorsionGen]; exact addOrderOf_dvd_natCard _
  have hL : L ∣ Nat.card (Point Ed25519) := by
    rw [← addOrderOf_basepoint]; exact addOrderOf_dvd_natCard _
  have hcop : Nat.Coprime 8 L := by
    have h2 : Nat.Coprime 2 L :=
      (Nat.coprime_primes Nat.prime_two PrimeCert.prime_L).mpr (by norm_num [L])
    simpa using Nat.Coprime.pow_left 3 h2
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop h8 hL

/-! ## Step 3: the count -/

/-- **`Nat.card (Point Ed25519) = 8 * L`.** The order is a multiple of `8 * L`, and at most `2p`,
and `2p < 16 * L`, so it is `8 * L` exactly. -/
theorem card_eq : Nat.card (Point Ed25519) = 8 * L := by
  obtain ⟨k, hk⟩ := eight_mul_L_dvd_card
  have hle : Nat.card (Point Ed25519) ≤ 2 * p := by
    simpa [Nat.card_eq_fintype_card] using card_le
  have hpos : 0 < Nat.card (Point Ed25519) := Nat.card_pos
  have hlt : 2 * p < 16 * L := by norm_num [p, L]
  have hk1 : k = 1 := by
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k
      · exfalso; rw [hk] at hpos; simp at hpos
      · rfl
    · exfalso
      have : 16 * L ≤ 8 * L * k := by
        calc 16 * L = 8 * L * 2 := by ring
          _ ≤ 8 * L * k := Nat.mul_le_mul_left _ h
      omega
  rw [hk, hk1, mul_one]

/-- Every point is killed by `8 * L`. -/
theorem eight_mul_L_nsmul_eq_zero (P : Point Ed25519) : (8 * L) • P = 0 := by
  rw [← card_eq, Nat.card_eq_fintype_card]
  exact card_nsmul_eq_zero

end Edwards

end Solanalib.Math.Curve25519Dalek
