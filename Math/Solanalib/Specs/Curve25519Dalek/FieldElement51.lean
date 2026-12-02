module

public import Std

@[expose] public section

/-!
# Direct serial u64 field arithmetic

Functional transcription of `backend/serial/u64/field.rs` in curve25519-dalek 4.1.3.
The five 51-bit radix limbs, weak reduction, specialized squaring coefficients and carry
order follow the source. Explicit truncations model its release wrapping arithmetic.
Mathematical validity and limb bounds are separate propositions, rather than runtime guards.
See `licenses/curve25519-dalek.txt` for the upstream license.
-/

namespace Solanalib.Specs.Curve25519Dalek

/-- The stored limbs of the selected Rust field backend. -/
structure FieldElement51 where
  /-- Source words, with mathematical limb bounds stated separately. -/
  limbs : Vector Nat 5
  deriving DecidableEq, Repr

namespace FieldElement51

/-- The bit bound used by the source precondition of a particular field operation. -/
def Bounded (bits : Nat) (a : FieldElement51) : Prop :=
  ∀ i : Fin 5, a.limbs[i] < 2^bits

/-- Assemble the source limb representation. -/
def ofLimbs (a0 a1 a2 a3 a4 : Nat) : FieldElement51 := ⟨#v[a0, a1, a2, a3, a4]⟩

/-- Truncate to a source `u64` word. -/
def word (a : Nat) : Nat := a % 2^64

/-- Truncate a source `u128` accumulator. -/
def wide (a : Nat) : Nat := a % 2^128

/-- Apply the source low-51-bit mask. -/
def low (a : Nat) : Nat := a % 2^51

/-- Widen two source words before multiplying. -/
def product (a b : Nat) : Nat := word a * word b

/-- The source zero constant. -/
def ZERO : FieldElement51 := ofLimbs 0 0 0 0 0

/-- The source one constant. -/
def ONE : FieldElement51 := ofLimbs 1 0 0 0 0

/-- The canonical source encoding of minus one. -/
def MINUS_ONE : FieldElement51 :=
  ofLimbs 2251799813685228 2251799813685247 2251799813685247
    2251799813685247 2251799813685247

/-- `FieldElement51::reduce`: compute all carry-outs before applying the weak reduction. -/
def reduce (limbs : Vector Nat 5) : FieldElement51 :=
  let a0 := word limbs[0]
  let a1 := word limbs[1]
  let a2 := word limbs[2]
  let a3 := word limbs[3]
  let a4 := word limbs[4]
  let c0 := a0 >>> 51
  let c1 := a1 >>> 51
  let c2 := a2 >>> 51
  let c3 := a3 >>> 51
  let c4 := a4 >>> 51
  ofLimbs (word (low a0 + c4 * 19)) (word (low a1 + c0))
    (word (low a2 + c1)) (word (low a3 + c2)) (word (low a4 + c3))

/-- Source limbwise addition, including word wrapping. -/
def add (a b : FieldElement51) : FieldElement51 :=
  ⟨a.limbs.zipWith (fun x y => word (x + y)) b.limbs⟩

/-- One padded subtraction in the source word arithmetic. -/
def paddedSub (a b padding : Nat) : Nat := word (word (a + padding) + 2^64 - word b)

/-- Source subtraction pads by `16 * p`, then weakly reduces the limbs. -/
def sub (a b : FieldElement51) : FieldElement51 :=
  reduce #v[paddedSub a.limbs[0] b.limbs[0] 36028797018963664,
    paddedSub a.limbs[1] b.limbs[1] 36028797018963952,
    paddedSub a.limbs[2] b.limbs[2] 36028797018963952,
    paddedSub a.limbs[3] b.limbs[3] 36028797018963952,
    paddedSub a.limbs[4] b.limbs[4] 36028797018963952]

/-- `FieldElement51::negate`, returning the replacement value of the mutated source object. -/
def negate (a : FieldElement51) : FieldElement51 :=
  reduce #v[paddedSub 0 a.limbs[0] 36028797018963664,
    paddedSub 0 a.limbs[1] 36028797018963952,
    paddedSub 0 a.limbs[2] 36028797018963952,
    paddedSub 0 a.limbs[3] 36028797018963952,
    paddedSub 0 a.limbs[4] 36028797018963952]

/-- The value selected by the source valid Boolean `Choice`. -/
def conditionalSelect (a b : FieldElement51) (choice : Bool) : FieldElement51 :=
  if choice then b else a

/-- The carry sequence shared verbatim by source multiplication and each squaring round. -/
def carryProduct (c0 c1 c2 c3 c4 : Nat) : FieldElement51 :=
  let d0 := wide c0
  let d1 := wide (wide c1 + word (d0 >>> 51))
  let d2 := wide (wide c2 + word (d1 >>> 51))
  let d3 := wide (wide c3 + word (d2 >>> 51))
  let d4 := wide (wide c4 + word (d3 >>> 51))
  let carry := word (d4 >>> 51)
  let out0 := word (low (word d0) + carry * 19)
  let out1 := word (low (word d1) + (out0 >>> 51))
  ofLimbs (low out0) out1 (low (word d2)) (low (word d3)) (low (word d4))

/-- The source five-coefficient multiplication and its serial carry chain. -/
def mul (left right : FieldElement51) : FieldElement51 :=
  let a := left.limbs
  let b := right.limbs
  let b1_19 := word (b[1] * 19)
  let b2_19 := word (b[2] * 19)
  let b3_19 := word (b[3] * 19)
  let b4_19 := word (b[4] * 19)
  let c0 := wide (product a[0] b[0] + product a[4] b1_19 + product a[3] b2_19 +
    product a[2] b3_19 + product a[1] b4_19)
  let c1 := wide (product a[1] b[0] + product a[0] b[1] + product a[4] b2_19 +
    product a[3] b3_19 + product a[2] b4_19)
  let c2 := wide (product a[2] b[0] + product a[1] b[1] + product a[0] b[2] +
    product a[4] b3_19 + product a[3] b4_19)
  let c3 := wide (product a[3] b[0] + product a[2] b[1] + product a[1] b[2] +
    product a[0] b[3] + product a[4] b4_19)
  let c4 := wide (product a[4] b[0] + product a[3] b[1] + product a[2] b[2] +
    product a[1] b[3] + product a[0] b[4])
  carryProduct c0 c1 c2 c3 c4

/-- One source `pow2k` iteration, retaining the specialized squaring coefficients. -/
def squareRound (value : FieldElement51) : FieldElement51 :=
  let a := value.limbs
  let a3_19 := word (19 * a[3])
  let a4_19 := word (19 * a[4])
  let c0 := wide (product a[0] a[0] + 2 * (product a[1] a4_19 + product a[2] a3_19))
  let c1 := wide (product a[3] a3_19 + 2 * (product a[0] a[1] + product a[2] a4_19))
  let c2 := wide (product a[1] a[1] + 2 * (product a[0] a[2] + product a[4] a3_19))
  let c3 := wide (product a[4] a4_19 + 2 * (product a[0] a[3] + product a[1] a[2]))
  let c4 := wide (product a[2] a[2] + 2 * (product a[0] a[4] + product a[1] a[3]))
  carryProduct c0 c1 c2 c3 c4

/-- The pure state-passing form of repeated source squaring. -/
def pow2kLoop (value : FieldElement51) : Nat → FieldElement51
  | 0 => value
  | count + 1 => pow2kLoop (squareRound value) count

/-- `pow2k` uses a source do-while loop. Zero takes `2^32` iterations in the release profile,
where the initial debug assertion is absent and the `u32` decrement wraps. -/
def pow2k (value : FieldElement51) (count : UInt32) : FieldElement51 :=
  pow2kLoop value (if count.toNat = 0 then 2^32 else count.toNat)

/-- Source squaring calls the specialized loop for one iteration. -/
def square (value : FieldElement51) : FieldElement51 := pow2k value 1

/-- Source doubled squaring multiplies each resulting limb by two. -/
def square2 (value : FieldElement51) : FieldElement51 :=
  ⟨(pow2k value 1).limbs.map (fun limb => word (limb * 2))⟩

/-- The source little-endian eight-byte load, at the fixed in-range offsets used below. -/
def load8 (bytes : Vector UInt8 32) (offset : Nat) : Nat :=
  (List.range 8).foldl (fun acc i => acc ||| (bytes.toArray[offset + i]!.toNat <<< (8 * i))) 0

/-- Source decoding takes the low 255 bits and does not check canonical encoding. -/
def from_bytes (bytes : Vector UInt8 32) : FieldElement51 :=
  ofLimbs (low (load8 bytes 0)) (low (load8 bytes 6 >>> 3))
    (low (load8 bytes 12 >>> 6)) (low (load8 bytes 19 >>> 1)) (low (load8 bytes 24 >>> 12))

/-- Source canonical serialization: weak reduction, the carry of `h + 19`, then byte packing. -/
def as_bytes (value : FieldElement51) : Vector UInt8 32 :=
  let h := (reduce value.limbs).limbs
  let q0 := word (h[0] + 19) >>> 51
  let q1 := word (h[1] + q0) >>> 51
  let q2 := word (h[2] + q1) >>> 51
  let q3 := word (h[3] + q2) >>> 51
  let q4 := word (h[4] + q3) >>> 51
  let t0 := word (h[0] + 19 * q4)
  let t1 := word (h[1] + (t0 >>> 51))
  let t2 := word (h[2] + (t1 >>> 51))
  let t3 := word (h[3] + (t2 >>> 51))
  let t4 := word (h[4] + (t3 >>> 51))
  let s := #v[low t0, low t1, low t2, low t3, low t4]
  let byte := UInt8.ofNat
  #v[byte s[0], byte (s[0] >>> 8), byte (s[0] >>> 16), byte (s[0] >>> 24),
    byte (s[0] >>> 32), byte (s[0] >>> 40), byte ((s[0] >>> 48) ||| (word (s[1] <<< 3))),
    byte (s[1] >>> 5), byte (s[1] >>> 13), byte (s[1] >>> 21), byte (s[1] >>> 29),
    byte (s[1] >>> 37), byte ((s[1] >>> 45) ||| (word (s[2] <<< 6))),
    byte (s[2] >>> 2), byte (s[2] >>> 10), byte (s[2] >>> 18), byte (s[2] >>> 26),
    byte (s[2] >>> 34), byte (s[2] >>> 42), byte ((s[2] >>> 50) ||| (word (s[3] <<< 1))),
    byte (s[3] >>> 7), byte (s[3] >>> 15), byte (s[3] >>> 23), byte (s[3] >>> 31),
    byte (s[3] >>> 39), byte ((s[3] >>> 47) ||| (word (s[4] <<< 4))),
    byte (s[4] >>> 4), byte (s[4] >>> 12), byte (s[4] >>> 20), byte (s[4] >>> 28),
    byte (s[4] >>> 36), byte (s[4] >>> 44)]

end FieldElement51

end Solanalib.Specs.Curve25519Dalek
