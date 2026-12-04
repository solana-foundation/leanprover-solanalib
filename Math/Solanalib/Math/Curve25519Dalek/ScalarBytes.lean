import Solanalib.Math.Curve25519Dalek.ScalarArithmetic

/-!
# Byte representations of direct Dalek scalars

The byte packing, word packing and bit slicing arguments adapt the existing Dalek
`Scalar52::as_bytes` and `Scalar52::from_bytes` proofs to the pure Lean functions.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek

set_option exponentiation.threshold 520

/-- The little-endian integer represented by an arbitrary byte vector. -/
def bytesNat {n : Nat} (bytes : Vector UInt8 n) : Nat :=
  ∑ i : Fin n, 2^(8 * i.val) * bytes[i].toNat

/-- One prefix of the byte-loading loop, before any word or limb slicing. -/
def bytePrefix {n : Nat} (bytes : Vector UInt8 n) (offset count : Nat) : Nat :=
  ∑ i ∈ Finset.range count, bytes.toArray[offset + i]!.toNat * 2^(8 * i)

/-- A prefix of byte loads fits in the corresponding number of bits. -/
theorem bytePrefix_bound {n : Nat} (bytes : Vector UInt8 n) (offset count : Nat) :
    bytePrefix bytes offset count < 2^(8 * count) := by
  induction count with
  | zero => simp [bytePrefix]
  | succ count ih =>
    have byteBound : bytes.toArray[offset + count]!.toNat < 256 := UInt8.toNat_lt _
    have positive : 0 < 2^(8 * count) := by positivity
    simp only [bytePrefix, Finset.sum_range_succ] at ih ⊢
    rw [show 8 * (count + 1) = 8 * count + 8 by omega, Nat.pow_add]
    norm_num only [Nat.reducePow]
    nlinarith

/-- The source byte-loading OR fold equals its little-endian integer sum. -/
theorem bytePrefix_or {n : Nat} (bytes : Vector UInt8 n) (offset count : Nat) :
    (List.range count).foldl
      (fun acc i => acc ||| (bytes.toArray[offset + i]!.toNat <<< (8 * i))) 0 =
        bytePrefix bytes offset count := by
  induction count with
  | zero => simp [bytePrefix]
  | succ count ih =>
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, ih]
    rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt
      (bytePrefix_bound bytes offset count)]
    simp only [bytePrefix, Finset.sum_range_succ, Nat.shiftLeft_eq]
    omega

private theorem bytesNat_eq_prefix {n : Nat} (bytes : Vector UInt8 n) :
    bytesNat bytes = bytePrefix bytes 0 n := by
  unfold bytesNat bytePrefix
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Nat.zero_add, getElem!_pos, Vector.size_toArray, i.isLt, Vector.getElem_toArray,
    Fin.getElem_fin, Nat.mul_comm]

/-- Expand byte interpretation as a range sum, for the shared scalar and field layouts. -/
theorem bytesNat_eq_sum_range {n : Nat} (bytes : Vector UInt8 n) :
    bytesNat bytes = ∑ i ∈ Finset.range n, bytes.toArray[i]!.toNat * 2^(8 * i) := by
  simpa only [bytePrefix, Nat.zero_add] using bytesNat_eq_prefix bytes

/-- A byte vector occupies at most eight bits per stored byte. -/
theorem bytesNat_bound {n : Nat} (bytes : Vector UInt8 n) : bytesNat bytes < 2^(8 * n) := by
  rw [bytesNat_eq_prefix]
  exact bytePrefix_bound bytes 0 n

/-- The weighted contribution of each byte is bounded by the complete represented integer. -/
theorem bytesNat_term_le {n : Nat} (bytes : Vector UInt8 n) (i : Fin n) :
    2^(8 * i.val) * (bytes[i.val]'i.isLt).toNat ≤ bytesNat bytes := by
  exact Finset.single_le_sum
    (f := fun j : Fin n => 2^(8 * j.val) * (bytes[j.val]'j.isLt).toNat)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- The byte interpretation is the standard base-256 digit interpretation. -/
theorem bytesNat_eq_ofDigits {n : Nat} (bytes : Vector UInt8 n) :
    bytesNat bytes = Nat.ofDigits 256 (bytes.toList.map UInt8.toNat) := by
  rw [Nat.ofDigits_eq_sum_mapIdx, ← Fin.sum_univ_getElem]
  simp only [List.getElem_mapIdx, List.getElem_map, Vector.getElem_toList,
    bytesNat, Fin.getElem_fin]
  refine Fintype.sum_equiv (finCongr (show n =
    (List.mapIdx (fun i a => a * 256^i) (bytes.toList.map UInt8.toNat)).length by simp))
    _ _ ?_
  intro i
  change 2^(8 * i.val) * bytes[i.val].toNat = bytes[i.val].toNat * 256^i.val
  rw [Nat.pow_mul]
  norm_num only [Nat.reducePow]
  exact Nat.mul_comm _ _

/-- Byte vectors of the same length are determined by their little-endian integer. -/
theorem bytesNat_injective {n : Nat} : Function.Injective (@bytesNat n) := by
  intro a b equal
  rw [bytesNat_eq_ofDigits, bytesNat_eq_ofDigits] at equal
  have digits := Nat.ofDigits_inj_of_len_eq (by decide : 1 < 256)
    (by simp : (a.toList.map UInt8.toNat).length = (b.toList.map UInt8.toNat).length)
    (by intro x hx; obtain ⟨byte, _, rfl⟩ := List.mem_map.mp hx; exact UInt8.toNat_lt byte)
    (by intro x hx; obtain ⟨byte, _, rfl⟩ := List.mem_map.mp hx; exact UInt8.toNat_lt byte)
    equal
  apply Vector.toList_inj.mp
  exact (List.map_inj_right (fun _ _ h => UInt8.toNat_inj.mp h)).mp digits

/-- The source byte-loading loop produces its exact little-endian sum and a 64-bit word. -/
theorem scalar52_load8_value {n : Nat} (bytes : Vector UInt8 n) (offset : Nat) :
    Scalar52.load8 bytes offset = bytePrefix bytes offset 8 ∧
      Scalar52.load8 bytes offset < 2^64 := by
  have value := bytePrefix_or bytes offset 8
  refine ⟨value, ?_⟩
  rw [show Scalar52.load8 bytes offset = bytePrefix bytes offset 8 from value]
  exact bytePrefix_bound bytes offset 8

private lemma byte_sum_split_three {n : Nat} (f : Nat → Nat) (i : Nat) (hi : i + 8 ≤ n) :
    ∑ k ∈ Finset.range n, f k =
      (∑ k ∈ Finset.range i, f k)
      + (∑ k ∈ Finset.range 8, f (i + k))
      + (∑ k ∈ Finset.range (n - (i + 8)), f (i + 8 + k)) := by
  conv_lhs => rw [show (n : Nat) = (i + 8) + (n - (i + 8)) from by omega,
    Finset.sum_range_add, Finset.sum_range_add (n := i) (m := 8)]

/-- Each in-range eight-byte source load is the corresponding 64-bit integer slice. -/
theorem scalar52_load8_slice {n : Nat} (bytes : Vector UInt8 n) (i : Nat) (hi : i + 8 ≤ n) :
    Scalar52.load8 bytes i = (bytesNat bytes / 2^(8 * i)) % 2^64 := by
  have loading : Scalar52.load8 bytes i = bytePrefix bytes i 8 :=
    bytePrefix_or bytes i 8
  rw [loading]
  let lower := bytePrefix bytes 0 i
  let middle := bytePrefix bytes i 8
  let upper := bytePrefix bytes (i + 8) (n - (i + 8))
  have lowerBound : lower < 2^(8 * i) := bytePrefix_bound bytes 0 i
  have middleBound : middle < 2^64 := bytePrefix_bound bytes i 8
  have split : bytesNat bytes = lower + 2^(8 * i) * middle + 2^(8 * (i + 8)) * upper := by
    rw [bytesNat_eq_sum_range, byte_sum_split_three _ i hi]
    have lowEq : ∑ k ∈ Finset.range i, bytes.toArray[k]!.toNat * 2^(8 * k) = lower := by
      simp only [lower, bytePrefix, Nat.zero_add]
    have midEq : ∑ k ∈ Finset.range 8,
        bytes.toArray[i + k]!.toNat * 2^(8 * (i + k)) = 2^(8 * i) * middle := by
      simp only [middle, bytePrefix, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show 8 * (i + j) = 8 * i + 8 * j by omega, Nat.pow_add]
      ring
    have upperEq : ∑ k ∈ Finset.range (n - (i + 8)),
        bytes.toArray[i + 8 + k]!.toNat * 2^(8 * (i + 8 + k)) =
          2^(8 * (i + 8)) * upper := by
      simp only [upper, bytePrefix, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [show 8 * (i + 8 + j) = 8 * (i + 8) + 8 * j by omega, Nat.pow_add]
      ring
    rw [lowEq, midEq, upperEq]
  rw [split,
    show 2^(8 * (i + 8)) = 2^(8 * i) * 2^64 by
      rw [show 8 * (i + 8) = 8 * i + 64 by omega, Nat.pow_add],
    show lower + 2^(8 * i) * middle + 2^(8 * i) * 2^64 * upper =
      lower + (middle + 2^64 * upper) * 2^(8 * i) by ring,
    Nat.add_mul_div_right _ _ (by positivity),
    Nat.div_eq_of_lt lowerBound, Nat.zero_add, Nat.add_mul_mod_self_left]
  exact (Nat.mod_eq_of_lt middleBound).symm

/-- Splitting into consecutive bytes reconstructs a 52-bit limb and its high nibble. -/
private theorem decompose_limb_52 (x : Nat) :
    x = x % 2^8 + 2^8 * (x >>> 8 % 2^8) + 2^16 * (x >>> 16 % 2^8) +
      2^24 * (x >>> 24 % 2^8) + 2^32 * (x >>> 32 % 2^8) +
      2^40 * (x >>> 40 % 2^8) + 2^48 * (x >>> 48) := by
  simp only [Nat.shiftRight_eq_div_pow]
  omega

/-- The shifted limb supplies one low nibble and the following six bytes. -/
private theorem decompose_limb_shift4 (x : Nat) (bound : x < 2^52) :
    x <<< 4 % 2^8 + 2^8 * (x >>> 4 % 2^8) + 2^16 * (x >>> 12 % 2^8) +
      2^24 * (x >>> 20 % 2^8) + 2^32 * (x >>> 28 % 2^8) +
      2^40 * (x >>> 36 % 2^8) + 2^48 * (x >>> 44 % 2^8) = 2^4 * x := by
  simp only [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

private theorem decompose_limb_48 (x : Nat) (bound : x < 2^48) :
    x = x % 2^8 + 2^8 * (x >>> 8 % 2^8) + 2^16 * (x >>> 16 % 2^8) +
      2^24 * (x >>> 24 % 2^8) + 2^32 * (x >>> 32 % 2^8) +
      2^40 * (x >>> 40 % 2^8) := by
  have decomposition := decompose_limb_52 x
  simp only [Nat.shiftRight_eq_div_pow] at decomposition ⊢
  omega

private theorem decompose_or_shared (x y : Nat) (bound : x < 2^52) :
    ((x >>> 48 ||| y <<< 4) % 2^8) = (x >>> 48) + (y <<< 4 % 2^8) := by
  have high : x >>> 48 < 2^4 := by
    rw [Nat.shiftRight_eq_div_pow]
    omega
  rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt high]
  simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow] at *
  omega

/-- Packing the source limb layout preserves its integer value when the top limb fits. -/
theorem scalar52_as_bytes_value (a : Scalar52) (bounded : a.WF)
    (top : a.limbs[4] < 2^48) :
    bytesNat (Scalar52.as_bytes a) = Scalar52_as_Nat a := by
  have d0 := decompose_limb_52 a.limbs[0]
  have d1 := decompose_limb_shift4 a.limbs[1] (bounded 1)
  have d2 := decompose_limb_52 a.limbs[2]
  have d3 := decompose_limb_shift4 a.limbs[3] (bounded 3)
  have d4 := decompose_limb_48 a.limbs[4] top
  have shared6 := decompose_or_shared a.limbs[0] a.limbs[1] (bounded 0)
  have shared19 := decompose_or_shared a.limbs[2] a.limbs[3] (bounded 2)
  rw [scalar52_value_eq, bytesNat_eq_prefix]
  simp only [bytePrefix, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
  norm_num only [Scalar52.as_bytes, List.getElem!_toArray, List.getElem!_cons_zero,
    List.getElem!_cons_succ, Nat.zero_add, Nat.reduceMul, UInt8.toNat_ofNat']
  norm_num only [Nat.reducePow] at shared6 shared19
  rw [shared6, shared19]
  omega

/-- A canonical scalar is small enough for the source 32-byte packing operation. -/
theorem scalar52_as_bytes_value_of_canonical (a : Scalar52) (bounded : a.WF)
    (canonical : Scalar52_as_Nat a < L) :
    bytesNat (Scalar52.as_bytes a) = Scalar52_as_Nat a := by
  apply scalar52_as_bytes_value a bounded
  rw [scalar52_value_eq] at canonical
  dsimp only [L] at canonical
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
    _ = x + c * (y % d) := by simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt bound]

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

/-- The existing scalar bit-slicing identity, independent of representation types. -/
private theorem bit_slicing_identity (w0 w1 w2 w3 : Nat) :
    w0 % 2^52 + (w0 / 2^52 + w1 % 2^40 * 2^12) * 2^52 +
      (w1 / 2^40 + w2 % 2^28 * 2^24) * 2^104 +
      (w2 / 2^28 + w3 % 2^16 * 2^36) * 2^156 + w3 / 2^16 * 2^208 =
        w0 + w1 * 2^64 + w2 * 2^128 + w3 * 2^192 := by
  have := Nat.div_add_mod w0 (2^52)
  have := Nat.div_add_mod w1 (2^40)
  have := Nat.div_add_mod w2 (2^28)
  have := Nat.div_add_mod w3 (2^16)
  omega

private theorem slice_words32 (w0 w1 w2 w3 : Nat)
    (h0 : w0 < 2^64) (h1 : w1 < 2^64) (h2 : w2 < 2^64) (h3 : w3 < 2^64) :
    Scalar52_as_Nat (Scalar52.ofLimbs (Scalar52.low w0)
      (Scalar52.low ((w0 >>> 52) ||| (w1 <<< 12)))
      (Scalar52.low ((w1 >>> 40) ||| (w2 <<< 24)))
      (Scalar52.low ((w2 >>> 28) ||| (w3 <<< 36))) ((w3 >>> 16) % 2^48)) =
        w0 + w1 * 2^64 + w2 * 2^128 + w3 * 2^192 := by
  rw [scalar52_value_eq]
  simp only [Scalar52.ofLimbs, Vector.getElem_mk, List.getElem_toArray,
    List.getElem_cons_zero, List.getElem_cons_succ]
  rw [slice_join w0 w1 52 12 h0 (by decide),
    slice_join w1 w2 40 24 h1 (by decide), slice_join w2 w3 28 36 h2 (by decide)]
  have top : (w3 >>> 16) % 2^48 = w3 / 2^16 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega)]
  rw [top]
  have splitting := bit_slicing_identity w0 w1 w2 w3
  dsimp only [Scalar52.low]
  norm_num only [Nat.reduceSub]
  omega

private theorem four_words_eq_bytes (bytes : Vector UInt8 32) :
    Scalar52.load8 bytes 0 + Scalar52.load8 bytes 8 * 2^64 +
      Scalar52.load8 bytes 16 * 2^128 + Scalar52.load8 bytes 24 * 2^192 =
        bytesNat bytes := by
  rw [(scalar52_load8_value bytes 0).1, (scalar52_load8_value bytes 8).1,
    (scalar52_load8_value bytes 16).1, (scalar52_load8_value bytes 24).1,
    bytesNat_eq_prefix]
  simp only [bytePrefix, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.zero_add, Nat.reduceAdd, Nat.reduceMul]
  ring

/-- The direct unpacking operation preserves the complete 256-bit input integer. -/
theorem scalar52_from_bytes_value (bytes : Vector UInt8 32) :
    Scalar52_as_Nat (Scalar52.from_bytes bytes) = bytesNat bytes := by
  unfold Scalar52.from_bytes
  rw [slice_words32 _ _ _ _ (scalar52_load8_value bytes 0).2
    (scalar52_load8_value bytes 8).2 (scalar52_load8_value bytes 16).2
    (scalar52_load8_value bytes 24).2]
  exact four_words_eq_bytes bytes

/-- Unpacking always returns valid radix digits, before any scalar-order reduction. -/
theorem scalar52_from_bytes_wf (bytes : Vector UInt8 32) : (Scalar52.from_bytes bytes).WF := by
  intro i
  fin_cases i
  all_goals
    dsimp only [Scalar52.from_bytes, Scalar52.ofLimbs]
    first
    | exact Nat.mod_lt _ (by decide : 0 < 2^52)
    | exact Nat.lt_trans (Nat.mod_lt _ (by decide : 0 < 2^48)) (by decide : 2^48 < 2^52)

end Solanalib.Math.Curve25519Dalek
