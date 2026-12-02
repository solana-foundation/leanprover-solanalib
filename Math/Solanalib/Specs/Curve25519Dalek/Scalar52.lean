module

public import Std

@[expose] public section

/-!
# Dalek scalar arithmetic with five 52-bit limbs

Direct functional transcription of the serial u64 backend of curve25519-dalek 4.1.3.
The limb layout, Montgomery reduction, carry order and wrapping subtraction follow Rust.
Machine words are represented by natural numbers with explicit truncation at word operations.
This file does not establish field laws, constant-time behavior or Rust correspondence.
See `source-notes/functional-zk-verifiers.md` and `licenses/curve25519-dalek.txt`.
-/

namespace Solanalib.Specs.Curve25519Dalek

/-- The five stored limbs of Rust `backend::serial::u64::scalar::Scalar52`. -/
structure Scalar52 where
  /-- Little-endian radix-2^52 limbs, represented separately from their bounds. -/
  limbs : Vector Nat 5
  deriving DecidableEq, Repr

namespace Scalar52

/-- Source limb bounds. Canonicality modulo the group order is a separate condition. -/
def WF (a : Scalar52) : Prop := ∀ i : Fin 5, a.limbs[i] < 2^52

/-- Assemble the five limbs without silently reducing their values. -/
def ofLimbs (a0 a1 a2 a3 a4 : Nat) : Scalar52 := ⟨#v[a0, a1, a2, a3, a4]⟩

/-- The additive identity in the unpacked source representation. -/
def ZERO : Scalar52 := ofLimbs 0 0 0 0 0

/-- The group order in the source limb layout. -/
def L : Scalar52 :=
  ofLimbs 0x2631a5cf5d3ed 0xdea2f79cd6581 0x14def9 0 0x100000000000

/-- The source Montgomery factor, satisfying `L[0] * LFACTOR = -1 mod 2^52`. -/
def LFACTOR : Nat := 0x51da312547e1b

/-- The source representation of `2^260 mod L`. -/
def R : Scalar52 :=
  ofLimbs 0xf48bd6721e6ed 0x3bab5ac67e45a 0xfffffeb35e51b 0xfffffffffffff 0xfffffffffff

/-- The source representation of `2^520 mod L`. -/
def RR : Scalar52 :=
  ofLimbs 0x9d265e952d13b 0xd63c715bea69f 0x5be65cb687604 0x3dceec73d217f 0x9411b7c309a

/-- Truncate to the Rust `u64` value. -/
def word (a : Nat) : Nat := a % 2^64

/-- Truncate to the Rust `u128` value. -/
def wide (a : Nat) : Nat := a % 2^128

/-- Extract the low 52 bits of a word. -/
def low (a : Nat) : Nat := a % 2^52

/-- One step of the source wrapping borrow chain. -/
def borrowStep (a b previous : Nat) : Nat :=
  word (word a + 2^64 - word (b + previous / 2^63))

/-- One step of the source 52-bit carry chain. -/
def carryStep (a b previous : Nat) : Nat := word (a + b + previous / 2^52)

/-- `Scalar52::sub`: subtract, then conditionally add `L` using the final borrow mask. -/
def sub (a b : Scalar52) : Scalar52 :=
  let d0 := borrowStep a.limbs[0] b.limbs[0] 0
  let d1 := borrowStep a.limbs[1] b.limbs[1] d0
  let d2 := borrowStep a.limbs[2] b.limbs[2] d1
  let d3 := borrowStep a.limbs[3] b.limbs[3] d2
  let d4 := borrowStep a.limbs[4] b.limbs[4] d3
  let mask := word (((d4 / 2^63) ^^^ 1) + 2^64 - 1)
  let c0 := carryStep (low d0) (L.limbs[0] &&& mask) 0
  let c1 := carryStep (low d1) (L.limbs[1] &&& mask) c0
  let c2 := carryStep (low d2) (L.limbs[2] &&& mask) c1
  let c3 := carryStep (low d3) (L.limbs[3] &&& mask) c2
  let c4 := carryStep (low d4) (L.limbs[4] &&& mask) c3
  ofLimbs (low c0) (low c1) (low c2) (low c3) (low c4)

/-- `Scalar52::add`: propagate carries, then attempt one subtraction of `L`. -/
def add (a b : Scalar52) : Scalar52 :=
  let c0 := carryStep a.limbs[0] b.limbs[0] 0
  let c1 := carryStep a.limbs[1] b.limbs[1] c0
  let c2 := carryStep a.limbs[2] b.limbs[2] c1
  let c3 := carryStep a.limbs[3] b.limbs[3] c2
  let c4 := carryStep a.limbs[4] b.limbs[4] c3
  sub (ofLimbs (low c0) (low c1) (low c2) (low c3) (low c4)) L

/-- Widen two source words before multiplying them. -/
def product (a b : Nat) : Nat := word a * word b

/-- `Scalar52::mul_internal`: the same nine convolution coefficients as the Rust body. -/
def mul_internal (a b : Scalar52) : Vector Nat 9 :=
  let m := fun i j : Fin 5 => product a.limbs[i] b.limbs[j]
  #v[wide (m 0 0),
    wide (m 0 1 + m 1 0),
    wide (m 0 2 + m 1 1 + m 2 0),
    wide (m 0 3 + m 1 2 + m 2 1 + m 3 0),
    wide (m 0 4 + m 1 3 + m 2 2 + m 3 1 + m 4 0),
    wide (m 1 4 + m 2 3 + m 3 2 + m 4 1),
    wide (m 2 4 + m 3 3 + m 4 2),
    wide (m 3 4 + m 4 3),
    wide (m 4 4)]

/-- The first half-step of `Scalar52::montgomery_reduce`. -/
def part1 (sum : Nat) : Nat × Nat :=
  let s := wide sum
  let p := low (word (word s * LFACTOR))
  (wide (s + product p L.limbs[0]) / 2^52, p)

/-- The second half-step of `Scalar52::montgomery_reduce`. -/
def part2 (sum : Nat) : Nat × Nat :=
  let s := wide sum
  (s / 2^52, low (word s))

/-- `Scalar52::montgomery_reduce`, including the final conditional subtraction of `L`. -/
def montgomery_reduce (limbs : Vector Nat 9) : Scalar52 :=
  let (c0, n0) := part1 limbs[0]
  let (c1, n1) := part1 (c0 + limbs[1] + product n0 L.limbs[1])
  let (c2, n2) := part1 (c1 + limbs[2] + product n0 L.limbs[2] + product n1 L.limbs[1])
  let (c3, n3) := part1 (c2 + limbs[3] + product n1 L.limbs[2] + product n2 L.limbs[1])
  let (c4, n4) := part1
    (c3 + limbs[4] + product n0 L.limbs[4] + product n2 L.limbs[2] + product n3 L.limbs[1])
  let (c5, r0) := part2
    (c4 + limbs[5] + product n1 L.limbs[4] + product n3 L.limbs[2] + product n4 L.limbs[1])
  let (c6, r1) := part2 (c5 + limbs[6] + product n2 L.limbs[4] + product n4 L.limbs[2])
  let (c7, r2) := part2 (c6 + limbs[7] + product n3 L.limbs[4])
  let (c8, r3) := part2 (c7 + limbs[8] + product n4 L.limbs[4])
  sub (ofLimbs r0 r1 r2 r3 (word c8)) L

/-- `Scalar52::montgomery_mul`: multiply and divide by the Montgomery radix. -/
def montgomery_mul (a b : Scalar52) : Scalar52 := montgomery_reduce (mul_internal a b)

/-- `Scalar52::mul`: two Montgomery reductions, with the source `RR` constant. -/
def mul (a b : Scalar52) : Scalar52 :=
  let ab := montgomery_reduce (mul_internal a b)
  montgomery_reduce (mul_internal ab RR)

/-- Read eight bytes in source little-endian order. All callers use in-range offsets. -/
def load8 {n : Nat} (bytes : Vector UInt8 n) (offset : Nat) : Nat :=
  (List.range 8).foldl (fun acc i => acc ||| (bytes.toArray[offset + i]!.toNat <<< (8 * i))) 0

/-- `Scalar52::from_bytes`, retaining the five source shifts and masks. -/
def from_bytes (bytes : Vector UInt8 32) : Scalar52 :=
  let w0 := load8 bytes 0
  let w1 := load8 bytes 8
  let w2 := load8 bytes 16
  let w3 := load8 bytes 24
  ofLimbs (low w0) (low ((w0 >>> 52) ||| (w1 <<< 12)))
    (low ((w1 >>> 40) ||| (w2 <<< 24))) (low ((w2 >>> 28) ||| (w3 <<< 36)))
    ((w3 >>> 16) % 2^48)

/-- `Scalar52::from_bytes_wide`, splitting at bit 260 and reducing each half as in Rust. -/
def from_bytes_wide (bytes : Vector UInt8 64) : Scalar52 :=
  let w0 := load8 bytes 0
  let w1 := load8 bytes 8
  let w2 := load8 bytes 16
  let w3 := load8 bytes 24
  let w4 := load8 bytes 32
  let w5 := load8 bytes 40
  let w6 := load8 bytes 48
  let w7 := load8 bytes 56
  let lo := ofLimbs (low w0) (low ((w0 >>> 52) ||| (w1 <<< 12)))
    (low ((w1 >>> 40) ||| (w2 <<< 24))) (low ((w2 >>> 28) ||| (w3 <<< 36)))
    (low ((w3 >>> 16) ||| (w4 <<< 48)))
  let hi := ofLimbs (low (w4 >>> 4)) (low ((w4 >>> 56) ||| (w5 <<< 8)))
    (low ((w5 >>> 44) ||| (w6 <<< 20))) (low ((w6 >>> 32) ||| (w7 <<< 32))) (w7 >>> 20)
  add (montgomery_mul hi RR) (montgomery_mul lo R)

/-- `Scalar52::as_bytes`: retain the source byte positions and cross-limb joins. -/
def as_bytes (a : Scalar52) : Vector UInt8 32 :=
  let s := a.limbs
  let byte := UInt8.ofNat
  #v[byte s[0], byte (s[0] >>> 8), byte (s[0] >>> 16), byte (s[0] >>> 24),
    byte (s[0] >>> 32), byte (s[0] >>> 40), byte ((s[0] >>> 48) ||| (s[1] <<< 4)),
    byte (s[1] >>> 4), byte (s[1] >>> 12), byte (s[1] >>> 20), byte (s[1] >>> 28),
    byte (s[1] >>> 36), byte (s[1] >>> 44),
    byte s[2], byte (s[2] >>> 8), byte (s[2] >>> 16), byte (s[2] >>> 24),
    byte (s[2] >>> 32), byte (s[2] >>> 40), byte ((s[2] >>> 48) ||| (s[3] <<< 4)),
    byte (s[3] >>> 4), byte (s[3] >>> 12), byte (s[3] >>> 20), byte (s[3] >>> 28),
    byte (s[3] >>> 36), byte (s[3] >>> 44),
    byte s[4], byte (s[4] >>> 8), byte (s[4] >>> 16), byte (s[4] >>> 24),
    byte (s[4] >>> 32), byte (s[4] >>> 40)]

/-- Masking each stored limb supplies the representation bound. -/
theorem ofLimbs_low_wf (a0 a1 a2 a3 a4 : Nat) :
    WF (ofLimbs (low a0) (low a1) (low a2) (low a3) (low a4)) := by
  intro i
  rcases i with ⟨i, bounded⟩
  have positions : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases positions with position | position | position | position | position <;> subst i
  all_goals exact Nat.mod_lt _ (by decide)

/-- The wrapping subtraction returns five bounded limbs, independently of input bounds. -/
theorem sub_wf (a b : Scalar52) : WF (sub a b) := by
  unfold sub
  apply ofLimbs_low_wf

/-- Addition returns bounded limbs after the source conditional subtraction. -/
theorem add_wf (a b : Scalar52) : WF (add a b) := by
  unfold add
  apply sub_wf

/-- Montgomery reduction supplies the limb bounds needed by subsequent operations. -/
theorem montgomery_reduce_wf (limbs : Vector Nat 9) : WF (montgomery_reduce limbs) := by
  unfold montgomery_reduce
  apply sub_wf

/-- The concrete multiplication preserves the source limb representation bound. -/
theorem mul_wf (a b : Scalar52) : WF (mul a b) :=
  montgomery_reduce_wf _

/-- The wide constructor produces bounded limbs before packing to bytes. -/
theorem from_bytes_wide_wf (bytes : Vector UInt8 64) : WF (from_bytes_wide bytes) := by
  unfold from_bytes_wide
  apply add_wf

end Scalar52

end Solanalib.Specs.Curve25519Dalek
