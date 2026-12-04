import Solanalib.Math.Curve25519Dalek.Edwards.Curve

/-!
# Halving on Ed25519: the quadratic-residue input

`Math/Ristretto/Representation.lean` needs `IsEven P → ∃ Q, P = Q + Q`, where
`IsEven P := IsSquare (1 - P.y^2)`. This file supplies the arithmetic that makes the halving
construction go through.

## Where the construction comes from

Write `Q = (u, v)` and `w = v^2`. Substituting the curve equation for `Q` into the doubling
formula turns `y_{2Q} = y` into a **quadratic in `w`**:

  `d (1 + y) w^2 + 2 (1 - y d) w - (1 + y) = 0`,  discriminant/4 = `(1 + d) (1 + d y^2)`.

So a half of `P` exists exactly when that discriminant is a square, and then `u` is recovered from
`x (w - u^2) = 2 u v`, a quadratic in `u` with discriminant/4 = `w (1 + x^2)`.

Three squareness facts are therefore needed, and all three come from the two results below.

* `one_add_d_isSquare` — `1 + d` is a square, by exhibiting a root. This is what makes the
  discriminant a square exactly when `1 + d y^2` is.
* `mul_one_sub_d_mul_sq_eq` — **`(1 + d y^2) (1 - d x^2) = 1 + d`** on every curve point. Since
  `1 + d` is a square, the two factors are squares together, which is what ties the `u`-condition to
  the `w`-condition.

Combined with `1 - y^2 = -x^2 (1 + d y^2)` (also below) and `-1` being a square, everything
reduces to a single predicate:

  `IsEven P ↔ IsSquare (1 + d y^2) ↔ IsSquare (1 - d x^2) ↔ IsSquare (1 + x^2)`

for `x ≠ 0` and `y ≠ 0`.

## Root selection

The two roots of the `w`-quadratic multiply to `-1 / d`. `d` is not a square and `-1` is, so
`-1 / d` is not a square, and therefore **exactly one root is a square** — that is the one that is
`v^2` for an actual point; the other belongs to the quadratic twist.

`exists_half` at the end assembles all of this, and is what
`Math/Ristretto/Representation.IsEven_iff_in_doubling_image_right` is proved from.
-/

namespace Solanalib.Math.Curve25519Dalek

namespace Edwards

/-- `1 + d` is a square in `F_p`. Witness supplied directly; `d` is a fixed numeral, so the check is
a single multiplication. -/
theorem one_add_d_isSquare : IsSquare (1 + Ed25519.d) :=
  ⟨28684908821141429758912547916212233914183938327803420948194326298794999701186, by decide⟩

/-- **The identity that links the two squareness conditions.** On any curve point,
`(1 + d y²) (1 - d x²) = 1 + d`. -/
theorem mul_one_sub_d_mul_sq_eq (P : Point Ed25519) :
    (1 + Ed25519.d * P.y^2) * (1 - Ed25519.d * P.x^2) = 1 + Ed25519.d := by
  have ha : Ed25519.a = -1 := rfl
  have h := P.on_curve
  rw [ha] at h
  linear_combination Ed25519.d * h

/-- The curve equation, solved for `1 - y²`. -/
theorem one_sub_sq_y (P : Point Ed25519) :
    1 - P.y^2 = -P.x^2 * (1 + Ed25519.d * P.y^2) := by
  have ha : Ed25519.a = -1 := rfl
  have h := P.on_curve
  rw [ha] at h
  linear_combination -h

/-- The curve equation, solved for `1 + x²`. -/
theorem one_add_sq_x (P : Point Ed25519) :
    1 + P.x^2 = P.y^2 * (1 - Ed25519.d * P.x^2) := by
  have ha : Ed25519.a = -1 := rfl
  have h := P.on_curve
  rw [ha] at h
  linear_combination -h

/-- Multiplying by a non-zero square does not change squareness. -/
theorem isSquare_mul_sq_iff {b a : CurveField} (hb : b ≠ 0) :
    IsSquare (b^2 * a) ↔ IsSquare a := by
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨r / b, by field_simp; linear_combination hr⟩
  · rintro ⟨r, hr⟩
    exact ⟨b * r, by rw [hr]; ring⟩

/-- `-1` is a square, so negating does not change squareness. -/
theorem isSquare_neg_iff {a : CurveField} : IsSquare (-a) ↔ IsSquare a := by
  obtain ⟨i, hi⟩ := neg_one_is_square
  have hi0 : i ≠ 0 := by
    intro h
    rw [h, mul_zero] at hi
    exact absurd hi.symm (by decide)
  constructor
  · rintro ⟨r, hr⟩
    exact ⟨i * r, by linear_combination r^2 * hi - hr⟩
  · rintro ⟨r, hr⟩
    exact ⟨i * r, by linear_combination a * hi + i^2 * hr⟩

/-- Two factors of a non-zero square are squares together.

Info: the product must be non-zero. With `B = 0` the product is a
square and `B` is a square whatever `A` is. -/
theorem isSquare_iff_of_mul_isSquare {A B : CurveField} (hAB : A * B ≠ 0) (h : IsSquare (A * B)) :
    IsSquare A ↔ IsSquare B := by
  obtain ⟨s, hs⟩ := h
  have hA : A ≠ 0 := left_ne_zero_of_mul hAB
  have hB : B ≠ 0 := right_ne_zero_of_mul hAB
  constructor
  · rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := fun h0 => hA (by rw [hr, h0, mul_zero])
    exact ⟨s / r, by field_simp; linear_combination hs - B * hr⟩
  · rintro ⟨r, hr⟩
    have hr0 : r ≠ 0 := fun h0 => hB (by rw [hr, h0, mul_zero])
    exact ⟨s / r, by field_simp; linear_combination hs - A * hr⟩

/-! ## The characterisation

For a point with `x ≠ 0` and `y ≠ 0` the following are equivalent, which is what supplies both
squareness conditions of the halving construction from the single hypothesis `IsEven P`. -/

theorem one_add_d_ne_zero : (1 : CurveField) + Ed25519.d ≠ 0 := by decide

theorem one_add_d_mul_sq_ne_zero (P : Point Ed25519) : 1 + Ed25519.d * P.y^2 ≠ 0 := by
  intro h
  exact one_add_d_ne_zero (by rw [← mul_one_sub_d_mul_sq_eq P, h, zero_mul])

/-- `1 - y²` and `1 + d y²` differ by `-x²`, a non-zero square times `-1`. -/
theorem isSquare_one_sub_sq_y_iff (P : Point Ed25519) (hx : P.x ≠ 0) :
    IsSquare (1 - P.y^2) ↔ IsSquare (1 + Ed25519.d * P.y^2) := by
  rw [one_sub_sq_y P,
    show -P.x^2 * (1 + Ed25519.d * P.y^2) = -(P.x^2 * (1 + Ed25519.d * P.y^2)) from by ring,
    isSquare_neg_iff, isSquare_mul_sq_iff hx]

/-- **The two conditions of the halving are the same condition.** Their product is `1 + d`, which is
a square. -/
theorem isSquare_one_add_d_sq_iff (P : Point Ed25519) :
    IsSquare (1 + Ed25519.d * P.y^2) ↔ IsSquare (1 - Ed25519.d * P.x^2) :=
  isSquare_iff_of_mul_isSquare
    (by rw [mul_one_sub_d_mul_sq_eq P]; exact one_add_d_ne_zero)
    (by rw [mul_one_sub_d_mul_sq_eq P]; exact one_add_d_isSquare)

/-- `1 + x²` and `1 - d x²` differ by `y²`, a non-zero square. -/
theorem isSquare_one_add_sq_x_iff (P : Point Ed25519) (hy : P.y ≠ 0) :
    IsSquare (1 + P.x^2) ↔ IsSquare (1 - Ed25519.d * P.x^2) := by
  rw [one_add_sq_x P, isSquare_mul_sq_iff hy]

/-- **Evenness gives the `u`-discriminant.** `IsSquare (1 - y²)` — the definition of `IsEven` —
implies `1 + x²` is a square, which is the discriminant condition for recovering `u` from
`x (w - u²) = 2 u v`. -/
theorem isSquare_one_add_sq_x_of_isSquare_one_sub_sq_y (P : Point Ed25519)
    (hx : P.x ≠ 0) (hy : P.y ≠ 0) (h : IsSquare (1 - P.y^2)) :
    IsSquare (1 + P.x^2) :=
  (isSquare_one_add_sq_x_iff P hy).mpr
    ((isSquare_one_add_d_sq_iff P).mp ((isSquare_one_sub_sq_y_iff P hx).mp h))

/-! ## Squareness bookkeeping -/

theorem isSquare_inv_iff {a : CurveField} : IsSquare a⁻¹ ↔ IsSquare a := by
  constructor <;> rintro ⟨r, hr⟩
  · exact ⟨r⁻¹, by rw [← mul_inv, ← hr, inv_inv]⟩
  · exact ⟨r⁻¹, by rw [hr, mul_inv]⟩

theorem d_ne_zero : Ed25519.d ≠ 0 := by decide

/-- `-1/d` is not a square: `d` is not a square and `-1` is. -/
theorem neg_inv_d_not_isSquare : ¬ IsSquare (-Ed25519.d⁻¹) := by
  rw [isSquare_neg_iff, isSquare_inv_iff]
  exact d_not_square

/-- In a finite field of odd characteristic, if a product is not a square then one of the factors
is. -/
theorem isSquare_of_not_isSquare_mul {a b : CurveField} (hab : ¬ IsSquare (a * b))
    (ha : ¬ IsSquare a) : IsSquare b := by
  by_contra hb
  exact hab (curve25519_dalek.math.FiniteField.isSquare_mul_of_not_isSquare
    curve25519_dalek.math.ringChar_ne_two ha hb)

/-! ## The quadratic satisfied by `w = v²` -/

/-- Substituting the curve equation for `Q = (u, v)` into the doubling formula turns
`y_{2Q} = y` into this quadratic in `w = v^2`. -/
def halveQuad (y w : CurveField) : CurveField :=
  Ed25519.d * (1 + y) * w^2 + 2 * (1 - y * Ed25519.d) * w - (1 + y)

/-- **The identity behind `u`.** In cleared form: with `m = (w-1)/(1+d w)` this says
`4 w m = x² (w - m)²`, which is what makes `m` a square and so lets `u` be taken. -/
theorem halve_key {y w : CurveField} (hw : halveQuad y w = 0) :
    4 * w * (w - 1) * (1 + Ed25519.d * w) * (1 + Ed25519.d * y^2)
      = (y^2 - 1) * (Ed25519.d * w^2 + 1)^2 := by
  simp only [halveQuad] at hw
  linear_combination (Ed25519.d * (2 * w * y - w^2 * (y - 1)) + 2 * w + y - 1) * hw

/-- The two roots of the quadratic multiply to `-1/d`. -/
theorem halve_root_mul {y r : CurveField} (hy : 1 + y ≠ 0)
    (hr : (1 + Ed25519.d) * (1 + Ed25519.d * y^2) = r * r) :
    (-(1 - y * Ed25519.d) + r) / (Ed25519.d * (1 + y))
        * ((-(1 - y * Ed25519.d) - r) / (Ed25519.d * (1 + y))) = -Ed25519.d⁻¹ := by
  have hd := d_ne_zero
  field_simp
  linear_combination hr

/-- Both quotients are roots. -/
theorem halve_root_pos {y r : CurveField} (hy : 1 + y ≠ 0)
    (hr : (1 + Ed25519.d) * (1 + Ed25519.d * y^2) = r * r) :
    halveQuad y ((-(1 - y * Ed25519.d) + r) / (Ed25519.d * (1 + y))) = 0 := by
  have hd := d_ne_zero
  unfold halveQuad
  field_simp
  linear_combination -hr

theorem halve_root_neg {y r : CurveField} (hy : 1 + y ≠ 0)
    (hr : (1 + Ed25519.d) * (1 + Ed25519.d * y^2) = r * r) :
    halveQuad y ((-(1 - y * Ed25519.d) - r) / (Ed25519.d * (1 + y))) = 0 := by
  have hd := d_ne_zero
  unfold halveQuad
  field_simp
  linear_combination -hr

/-- One of the two roots is a square. -/
theorem exists_square_root_of_halveQuad {y : CurveField} (hy : 1 + y ≠ 0)
    (h : IsSquare (1 + Ed25519.d * y^2)) :
    ∃ w, halveQuad y w = 0 ∧ IsSquare w := by
  obtain ⟨r, hr⟩ := one_add_d_isSquare.mul h
  set wp := (-(1 - y * Ed25519.d) + r) / (Ed25519.d * (1 + y)) with hwp
  set wm := (-(1 - y * Ed25519.d) - r) / (Ed25519.d * (1 + y)) with hwm
  by_cases hsq : IsSquare wp
  · exact ⟨wp, halve_root_pos hy hr, hsq⟩
  · refine ⟨wm, halve_root_neg hy hr, ?_⟩
    refine isSquare_of_not_isSquare_mul ?_ hsq
    rw [halve_root_mul hy hr]
    exact neg_inv_d_not_isSquare

/-! ## The halving -/

/-- **Every even point is a double.** `IsSquare (1 - y^2)` is by definition `IsEven P`, so this is
`Math/Ristretto/Representation.IsEven_iff_in_doubling_image_right`.

For `x = 0` the curve forces `y = ±1`, giving the identity and the order-two point, both handled
directly. Otherwise `w` is the square root of the quadratic, `v^2 = w`, and
`u = x (w - m) / (2 v)` with `m = (w-1)/(1+d w)`. Taking `u` in that form makes the `x`-coordinate
of `Q + Q` come out right by construction, so no sign analysis is needed. -/
theorem exists_half (P : Point Ed25519) (h : IsSquare (1 - P.y^2)) :
    ∃ Q : Point Ed25519, P = Q + Q := by
  have ha : Ed25519.a = -1 := rfl
  have hd := d_ne_zero
  by_cases hx : P.x = 0
  · -- `x = 0` forces `y^2 = 1`.
    have hy2 : (P.y - 1) * (P.y + 1) = 0 := by
      have hc := P.on_curve
      rw [ha, hx] at hc
      linear_combination hc
    rcases mul_eq_zero.mp hy2 with h1 | h1
    · refine ⟨0, ?_⟩
      have hP : P = 0 := Point.ext (by rw [hx]; rfl) (by rw [sub_eq_zero.mp h1]; rfl)
      rw [hP, add_zero]
    · -- `P = (0, -1)`, the double of `(√-1, 0)`.
      have hy : P.y = -1 := by linear_combination h1
      have hi := curve25519_dalek.math.sqrt_m1_sq
      have hon : Ed25519.a * curve25519_dalek.math.sqrt_m1^2 + (0 : CurveField)^2
          = 1 + Ed25519.d * curve25519_dalek.math.sqrt_m1^2 * (0 : CurveField)^2 := by
        simp only [Ed25519]
        linear_combination -hi
      refine ⟨⟨curve25519_dalek.math.sqrt_m1, 0, hon⟩, ?_⟩
      ext
      · rw [add_x, hx]
        simp only [Ed25519]
        field_simp
        ring
      · rw [add_y, hy]
        simp only [Ed25519]
        field_simp
        linear_combination -hi
  · -- `x ≠ 0`, so `y ≠ -1` and the quadratic is nondegenerate.
    have hy1 : 1 + P.y ≠ 0 := by
      intro h0
      have hyv : P.y = -1 := by linear_combination h0
      have hc := P.on_curve
      rw [ha, hyv] at hc
      have hz : P.x^2 * (1 + Ed25519.d) = 0 := by linear_combination -hc
      rcases mul_eq_zero.mp hz with h2 | h2
      · exact hx (by simpa using pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2)
      · exact one_add_d_ne_zero h2
    obtain ⟨w, hw, hwsq⟩ :=
      exists_square_root_of_halveQuad hy1 ((isSquare_one_sub_sq_y_iff P hx).mp h)
    have hwq : Ed25519.d * (1 + P.y) * w^2 + 2 * (1 - P.y * Ed25519.d) * w - (1 + P.y) = 0 := hw
    -- `w ≠ 0`, else the quadratic reads `-(1 + y) = 0`.
    have hw0 : w ≠ 0 := by
      intro h0
      rw [h0] at hwq
      exact hy1 (by linear_combination -hwq)
    -- `1 + d w ≠ 0`, else the quadratic reads `(1 - y)(w - 1) = 0`, and both cases contradict.
    have hdw : 1 + Ed25519.d * w ≠ 0 := by
      intro h0
      have hfac : (1 - P.y) * (w - 1) = 0 := by
        linear_combination hwq - ((1 + P.y) * w - 2 * P.y) * h0
      rcases mul_eq_zero.mp hfac with h2 | h2
      · have hyv : P.y = 1 := by linear_combination -h2
        have hc := P.on_curve
        rw [ha, hyv] at hc
        have hz : P.x^2 * (1 + Ed25519.d) = 0 := by linear_combination -hc
        rcases mul_eq_zero.mp hz with h3 | h3
        · exact hx (by simpa using pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h3)
        · exact one_add_d_ne_zero h3
      · have hw1 : w = 1 := by linear_combination h2
        rw [hw1, mul_one] at h0
        exact one_add_d_ne_zero h0
    have hdw' : (1 : CurveField) + w * Ed25519.d ≠ 0 := fun h0 => hdw (by linear_combination h0)
    set m := (w - 1) / (1 + Ed25519.d * w) with hmdef
    have hm : m * (1 + Ed25519.d * w) = w - 1 := by
      rw [hmdef, div_mul_cancel₀ _ hdw]
    -- `Q = (u, v)` lies on the curve exactly because of this.
    have hcurve_m : Ed25519.a * m + w = 1 + Ed25519.d * m * w := by rw [ha]; linear_combination -hm
    -- `w - m = 1 + d m w ≠ 0`, else `w^2 = -1 / d`, which is not a square.
    have hwm : w - m ≠ 0 := by
      intro h0
      have hmw : m = w := by linear_combination -h0
      rw [hmw] at hm
      exact neg_inv_d_not_isSquare
        ⟨w, by field_simp; linear_combination -hm⟩
    -- the curve equation for `P`, solved for `x^2`
    have hc : P.x^2 * (1 + Ed25519.d * P.y^2) = P.y^2 - 1 := by
      have hcv := P.on_curve
      rw [ha] at hcv
      linear_combination -hcv
    have hstar : 4 * w * (w - 1) * (1 + Ed25519.d * w)
        = P.x^2 * (Ed25519.d * w^2 + 1)^2 :=
      mul_right_cancel₀ (one_add_d_mul_sq_ne_zero P)
        (by linear_combination halve_key hw - (Ed25519.d * w^2 + 1)^2 * hc)
    have hkey : 4 * w * m = P.x^2 * (w - m)^2 := by
      rw [hmdef]; field_simp; linear_combination hstar
    obtain ⟨v, hv⟩ := hwsq
    have hv0 : v ≠ 0 := fun h0 => hw0 (by rw [hv, h0, mul_zero])
    have hvv : v * v = w := hv.symm
    set u := P.x * (w - m) / (2 * v) with hudef
    have hu2 : u * u = m := by
      rw [hudef]; field_simp; linear_combination -hkey - 4 * m * hvv
    -- the two denominators of the doubling, in terms of `w` and `m`
    have hden1 : 1 + Ed25519.d * u * u * v * v = w - m := by
      have hr : Ed25519.d * u * u * v * v = Ed25519.d * m * w := by
        rw [← hu2, ← hvv]; ring
      rw [hr, ha] at *
      linear_combination -hcurve_m
    have hden2 : 1 - Ed25519.d * u * u * v * v = 1 - Ed25519.d * m * w := by
      have hr : Ed25519.d * u * u * v * v = Ed25519.d * m * w := by
        rw [← hu2, ← hvv]; ring
      rw [hr]
    have hon : Ed25519.a * u^2 + v^2 = 1 + Ed25519.d * u^2 * v^2 := by
      have h1 : u^2 = m := by rw [← hu2]; ring
      have h2 : v^2 = w := by rw [← hvv]; ring
      rw [h1, h2]
      exact hcurve_m
    have hnum1 : u * v + v * u = P.x * (w - m) := by
      rw [hudef]; field_simp; ring
    have hnum2 : v * v - Ed25519.a * u * u = w + m := by
      rw [ha]; linear_combination hvv + hu2
    refine ⟨⟨u, v, hon⟩, ?_⟩
    obtain ⟨_, hne2⟩ := Ed25519.denomsNeZero (⟨u, v, hon⟩ : Point Ed25519) ⟨u, v, hon⟩
    rw [hden2] at hne2
    -- the `y`-coordinate of `Q + Q` is `y` exactly because `w` solves the quadratic
    have hyid : w + m = P.y * (1 - Ed25519.d * m * w) := by
      rw [hmdef]; field_simp; linear_combination hwq
    ext
    · rw [add_x, hden1, hnum1]
      field_simp
    · rw [add_y, hden2, hnum2, hyid]
      field_simp

end Edwards

end Solanalib.Math.Curve25519Dalek
