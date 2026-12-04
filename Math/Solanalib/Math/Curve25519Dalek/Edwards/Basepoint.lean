import Solanalib.Math.Curve25519Dalek.Edwards.Projective

/-! # Ed25519 Basepoint Order

This file contains the purely mathematical facts related to the ed25519 basepoint, independent of
any implementation representation.

Key results:
- `basepoint ≠ 0`
- `4 • basepoint ≠ 0`
- `L • basepoint = 0`

The two scalar-multiplication facts are read off the projective ladder of
`Math/Edwards/Projective.lean`.
-/

namespace Solanalib.Math.Curve25519Dalek

namespace Edwards


def basepoint : Point Ed25519 where
  x := 15112221349535400772501151409588531511454012693041857206046113283949847762202
  y := 46316835694926478169428394003475163141307993866256225615783033603165251855960
  on_curve := by decide

/-- The basepoint in projective coordinates, `Z = 1`. -/
def basepointProj : Proj := (basepoint.x, basepoint.y, 1)

theorem rep_basepointProj : Rep basepointProj basepoint :=
  ⟨one_ne_zero, by simp [basepointProj], by simp [basepointProj]⟩

theorem L_lt_two_pow : L < 2^253 := by
  norm_num [L]

set_option maxRecDepth 100000 in
/-- The Ed25519 basepoint has order L, i.e., L • basepoint = 0.

The ladder output represents `L • basepoint`; the two comparisons pin its affine coordinates to
`(0, 1)`. -/
theorem basepoint_order_L : L • basepoint = 0 :=
  eq_of_smulProj L_lt_two_pow rep_basepointProj (by decide) (by decide)

theorem basepoint_ne_zero : basepoint ≠ 0 := by decide

theorem four_nsmul_basepoint_ne_zero : 4 • basepoint ≠ 0 :=
  ne_zero_of_smulProj (f := 3) (by norm_num) rep_basepointProj (by decide)

end Edwards

end Solanalib.Math.Curve25519Dalek
