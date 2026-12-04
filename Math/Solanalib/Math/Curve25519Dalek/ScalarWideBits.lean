import Solanalib.Math.Curve25519Dalek.ScalarBytes

/-!
# Byte split in the direct wide scalar constructor

The existing Dalek bit-slicing argument is applied to the actual shifts, ORs and masks
of `Scalar52.from_bytes_wide`. Its low and high limb arrays reconstruct every 512-bit
input at the source bit-260 boundary, before either Montgomery reduction.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek

set_option exponentiation.threshold 520

/-- The low limb array created by the source wide constructor, before reduction. -/
def scalarWideLo (bytes : Vector UInt8 64) : Scalar52 :=
  let w0 := Scalar52.load8 bytes 0
  let w1 := Scalar52.load8 bytes 8
  let w2 := Scalar52.load8 bytes 16
  let w3 := Scalar52.load8 bytes 24
  let w4 := Scalar52.load8 bytes 32
  Scalar52.ofLimbs (Scalar52.low w0)
    (Scalar52.low ((w0 >>> 52) ||| (w1 <<< 12)))
    (Scalar52.low ((w1 >>> 40) ||| (w2 <<< 24)))
    (Scalar52.low ((w2 >>> 28) ||| (w3 <<< 36)))
    (Scalar52.low ((w3 >>> 16) ||| (w4 <<< 48)))

/-- The high limb array created by the source wide constructor, before reduction. -/
def scalarWideHi (bytes : Vector UInt8 64) : Scalar52 :=
  let w4 := Scalar52.load8 bytes 32
  let w5 := Scalar52.load8 bytes 40
  let w6 := Scalar52.load8 bytes 48
  let w7 := Scalar52.load8 bytes 56
  Scalar52.ofLimbs (Scalar52.low (w4 >>> 4))
    (Scalar52.low ((w4 >>> 56) ||| (w5 <<< 8)))
    (Scalar52.low ((w5 >>> 44) ||| (w6 <<< 20)))
    (Scalar52.low ((w6 >>> 32) ||| (w7 <<< 32))) (w7 >>> 20)

/-- The actual constructor reduces the two arrays and adds their canonical results. -/
theorem scalar52_from_bytes_wide_eq (bytes : Vector UInt8 64) :
    Scalar52.from_bytes_wide bytes =
      Scalar52.add (Scalar52.montgomery_mul (scalarWideHi bytes) Scalar52.RR)
        (Scalar52.montgomery_mul (scalarWideLo bytes) Scalar52.R) := rfl

/-- All five low limbs are bounded directly by their source masks. -/
theorem scalar_wide_lo_wf (bytes : Vector UInt8 64) : (scalarWideLo bytes).WF :=
  Scalar52.ofLimbs_low_wf _ _ _ _ _

/-- The high array has four masked limbs and a final shifted 64-bit source word. -/
theorem scalar_wide_hi_wf (bytes : Vector UInt8 64) : (scalarWideHi bytes).WF := by
  have highWord := (scalar52_load8_value bytes 56).2
  intro i
  fin_cases i
  all_goals
    dsimp only [scalarWideHi, Scalar52.ofLimbs]
    first
    | exact Nat.mod_lt _ (by decide : 0 < 2^52)
    | change Scalar52.load8 bytes 56 >>> 20 < 2^52
      rw [Nat.shiftRight_eq_div_pow]
      omega

private theorem join_mod (x y c d : Nat) (hd : 0 < d) (hx : x < c) :
    (x + c * y) % (c * d) = x + c * (y % d) := by
  have division := Nat.mod_add_div y d
  have remainder := Nat.mod_lt y hd
  have bound : x + c * (y % d) < c * d := by nlinarith
  calc
    (x + c * y) % (c * d) =
        (x + c * (y % d) + (c * d) * (y / d)) % (c * d) := by
      congr 1
      nlinarith
    _ = x + c * (y % d) := by
      simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bound]

private theorem slice_join (lo hi right left : Nat) (bound : lo < 2^(right + left))
    (width : left ≤ 52) :
    Scalar52.low ((lo >>> right) ||| (hi <<< left)) =
      lo / 2^right + 2^left * (hi % 2^(52 - left)) := by
  have lowBound : lo >>> right < 2^left := by
    rw [Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (by positivity)]
    simpa only [Nat.pow_add, Nat.mul_comm] using bound
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt lowBound]
  simp only [Scalar52.low, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] at *
  have radix : 2^52 = 2^left * 2^(52 - left) := by
    rw [← Nat.pow_add, Nat.add_sub_of_le width]
  rw [radix, Nat.add_comm, Nat.mul_comm hi]
  exact join_mod _ _ _ _ (by positivity) lowBound

private theorem low_slicing_identity (w0 w1 w2 w3 w4 : Nat) :
    w0 % 2^52 + (w0 / 2^52 + w1 % 2^40 * 2^12) * 2^52 +
      (w1 / 2^40 + w2 % 2^28 * 2^24) * 2^104 +
      (w2 / 2^28 + w3 % 2^16 * 2^36) * 2^156 +
      (w3 / 2^16 + w4 % 2^4 * 2^48) * 2^208 =
        w0 + w1 * 2^64 + w2 * 2^128 + w3 * 2^192 + w4 % 2^4 * 2^256 := by
  have := Nat.div_add_mod w0 (2^52)
  have := Nat.div_add_mod w1 (2^40)
  have := Nat.div_add_mod w2 (2^28)
  have := Nat.div_add_mod w3 (2^16)
  omega

private theorem high_slicing_identity (w4 w5 w6 w7 : Nat) :
    (w4 / 2^4) % 2^52 + (w4 / 2^56 + w5 % 2^44 * 2^8) * 2^52 +
      (w5 / 2^44 + w6 % 2^32 * 2^20) * 2^104 +
      (w6 / 2^32 + w7 % 2^20 * 2^32) * 2^156 + w7 / 2^20 * 2^208 =
        w4 / 2^4 + w5 * 2^60 + w6 * 2^124 + w7 * 2^188 := by
  have nestedDivision : (w4 / 2^4) / 2^52 = w4 / 2^56 := by
    rw [Nat.div_div_eq_div_mul]
    norm_num
  have h4 := Nat.div_add_mod (w4 / 2^4) (2^52)
  rw [nestedDivision] at h4
  have := Nat.div_add_mod w5 (2^44)
  have := Nat.div_add_mod w6 (2^32)
  have := Nat.div_add_mod w7 (2^20)
  omega

private theorem eight_words_eq_bytes (bytes : Vector UInt8 64) :
    Scalar52.load8 bytes 0 + Scalar52.load8 bytes 8 * 2^64 +
      Scalar52.load8 bytes 16 * 2^128 + Scalar52.load8 bytes 24 * 2^192 +
      Scalar52.load8 bytes 32 * 2^256 + Scalar52.load8 bytes 40 * 2^320 +
      Scalar52.load8 bytes 48 * 2^384 + Scalar52.load8 bytes 56 * 2^448 =
        bytesNat bytes := by
  rw [scalar52_load8_slice bytes 0 (by decide), scalar52_load8_slice bytes 8 (by decide),
    scalar52_load8_slice bytes 16 (by decide), scalar52_load8_slice bytes 24 (by decide),
    scalar52_load8_slice bytes 32 (by decide), scalar52_load8_slice bytes 40 (by decide),
    scalar52_load8_slice bytes 48 (by decide), scalar52_load8_slice bytes 56 (by decide)]
  have bound := bytesNat_bound bytes
  norm_num only [Nat.reduceMul, Nat.pow_zero, Nat.div_one] at bound ⊢
  omega

/-- The two source limb arrays retain the complete input, split at bit 260. -/
theorem scalar52_wide_split (bytes : Vector UInt8 64) :
    Scalar52_as_Nat (scalarWideLo bytes) + Scalar52_as_Nat (scalarWideHi bytes) * R =
      bytesNat bytes := by
  have h0 := (scalar52_load8_value bytes 0).2
  have h1 := (scalar52_load8_value bytes 8).2
  have h2 := (scalar52_load8_value bytes 16).2
  have h3 := (scalar52_load8_value bytes 24).2
  have h4 := (scalar52_load8_value bytes 32).2
  have h5 := (scalar52_load8_value bytes 40).2
  have h6 := (scalar52_load8_value bytes 48).2
  rw [scalar52_value_eq, scalar52_value_eq]
  simp only [scalarWideLo, scalarWideHi, Scalar52.ofLimbs, Vector.getElem_mk,
    List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
  rw [slice_join _ _ 52 12 h0 (by decide), slice_join _ _ 40 24 h1 (by decide),
    slice_join _ _ 28 36 h2 (by decide), slice_join _ _ 16 48 h3 (by decide),
    slice_join _ _ 56 8 h4 (by decide), slice_join _ _ 44 20 h5 (by decide),
    slice_join _ _ 32 32 h6 (by decide)]
  simp only [Scalar52.low, Nat.shiftRight_eq_div_pow, Nat.reduceSub]
  have lowSlice := low_slicing_identity (Scalar52.load8 bytes 0) (Scalar52.load8 bytes 8)
    (Scalar52.load8 bytes 16) (Scalar52.load8 bytes 24) (Scalar52.load8 bytes 32)
  have highSlice := high_slicing_identity (Scalar52.load8 bytes 32) (Scalar52.load8 bytes 40)
    (Scalar52.load8 bytes 48) (Scalar52.load8 bytes 56)
  have splitWord := Nat.div_add_mod (Scalar52.load8 bytes 32) (2^4)
  have allBytes := eight_words_eq_bytes bytes
  dsimp only [R]
  omega

end Solanalib.Math.Curve25519Dalek
