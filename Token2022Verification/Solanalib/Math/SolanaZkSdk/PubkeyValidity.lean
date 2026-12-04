import Solanalib.Math.Curve25519Dalek.Ristretto.Group

/-!
# Public-key validity

The relation and acceptance equation describe the Schnorr proof for the public key `P` on base
`Hp`. The witness is the reciprocal secret `w = s⁻¹`. The completeness theorem substitutes the
prover formulas for every challenge; the special-soundness theorem recovers a witness from the
specified accepting pair. The implementation guards and transcript correspondence are treated
in the direct verifier bridge. See `Token2022Verification/DEVELOPMENT.md` for provenance.
-/

namespace Solanalib.Math.SolanaZkSdk.PubkeyValidity

open Curve25519Dalek

/-! The field and the group are the deployed ones, written out: `ZMod L` is
𝔽_L for `L = 2^252 + 27742317777372353535851937790883648493`, and `Edwards.RistrettoGroup` is the
Ristretto quotient of Curve25519. The reused group development proves its order is exactly `L`. -/

-- Public generator (the ElGamal base `H`).
variable (Hp : Edwards.RistrettoGroup)

/-- **The witness is the scalar of the public key on the ElGamal base.** The equation permits
the zero witness. The implementation bridge treats the nonidentity guard separately. -/
def R (P : Edwards.RistrettoGroup) (w : ZMod L) : Prop :=
  P = w • Hp

/-- **The acceptance predicate is the documented algebraic equation.** The announcement is `Y`,
the challenge is `c`, and the response is `z`. -/
def accepts (P Y : Edwards.RistrettoGroup) (c z : ZMod L) : Prop :=
  Y = z • Hp - c • P

/-- **The extractor computes the witness by a response difference quotient.** -/
def extract (c c' z z' : ZMod L) : ZMod L :=
  (z - z') / (c - c')

/-- **Shared announcements and distinct challenges determine the extracted witness.**
Both accepting equations are needed to cancel the shared announcement. -/
theorem special_soundness
  (P Y : Edwards.RistrettoGroup) (c c' z z' : ZMod L) (hne : c ≠ c')
  (h : accepts Hp P Y c z) (h' : accepts Hp P Y c' z')
:
  R Hp P (extract c c' z z')
:= by
  simp only [extract, R]
  have hd : c - c' ≠ 0 := sub_ne_zero.mpr hne
  have e : z • Hp - c • P = z' • Hp - c' • P := h.symm.trans h'
  have k : (z - z') • Hp = (c - c') • P := by linear_combination (norm := module) e
  have hP : P = (c - c')⁻¹ • ((z - z') • Hp) := by
    rw [k, ← mul_smul, inv_mul_cancel₀ hd, one_smul]
  rw [hP]
  match_scalars
  ring

/-- **The prover formulas satisfy the acceptance equation for every challenge.** The witness
relation identifies the public key. The conclusion prescribes the announcement and response. -/
theorem completeness
  (P : Edwards.RistrettoGroup) (w : ZMod L) (hw : R Hp P w) (c y : ZMod L)
:
  accepts Hp P (y • Hp) c (c * w + y)
:= by
  simp only [accepts]
  rw [hw]
  module

/-! ## Scalar multiples of a nonzero point

A nonzero point distinguishes its scalar multiples over the deployed scalar field. -/

/-- **Equal multiples of a nonzero point have equal scalars.** The nonzero premise is required:
every scalar sends the zero point to zero. -/
theorem smul_left_injective_of_ne_zero
  (hH : Hp ≠ 0) {a b : ZMod L} (h : a • Hp = b • Hp)
:
  a = b
:= by
  have hz : (a - b) • Hp = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.mp hz with hab | hHp
  · exact sub_eq_zero.mp hab
  · exact absurd hHp hH


end Solanalib.Math.SolanaZkSdk.PubkeyValidity
