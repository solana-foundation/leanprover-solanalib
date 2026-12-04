module

public import Solanalib.Specs.Curve25519Dalek.Straus

@[expose] public section

/-!
# Direct Ristretto operations used by the verifier

The wrapper, decoding guards, coordinate formulas, compression and equality follow
`src/ristretto.rs` in curve25519-dalek 4.1.3. Stored fields are the concrete serial u64 values.
The three-term verifier multiplication uses the selected serial Straus implementation.
-/

namespace Solanalib.Specs.Curve25519Dalek

/-- The source Ristretto newtype around an extended Edwards representation. -/
structure RistrettoPoint where
  point : EdwardsPoint
  deriving Repr, DecidableEq

namespace RistrettoPoint

/-- Source Ristretto identity. -/
def identity : RistrettoPoint := ⟨EdwardsPoint.identity⟩

/-- The Boolean returned by source constant-time equality; no timing property is claimed. -/
def ct_eq (a b : RistrettoPoint) : Bool :=
  let X1Y2 := FieldElement51.mul a.point.X b.point.Y
  let Y1X2 := FieldElement51.mul a.point.Y b.point.X
  let X1X2 := FieldElement51.mul a.point.X b.point.X
  let Y1Y2 := FieldElement51.mul a.point.Y b.point.Y
  FieldElement51.ct_eq X1Y2 Y1X2 || FieldElement51.ct_eq X1X2 Y1Y2

/-- The source blanket `IsIdentity` implementation compares with the source identity. -/
def isIdentity (a : RistrettoPoint) : Bool := ct_eq a identity

/-- The canonical-encoding and nonnegative-scalar checks in source decompression. -/
def decompressStep1 (bytes : Vector UInt8 32) : Bool × Bool × FieldElement51 :=
  let s := FieldElement51.from_bytes bytes
  let checked := FieldElement51.as_bytes s
  (checked == bytes, FieldElement51.is_negative s, s)

/-- The coordinate calculation and final three checks in source decompression. -/
def decompressStep2 (s : FieldElement51) : Bool × Bool × Bool × RistrettoPoint :=
  let one := FieldElement51.ONE
  let ss := FieldElement51.square s
  let u1 := FieldElement51.sub one ss
  let u2 := FieldElement51.add one ss
  let u2_sqr := FieldElement51.square u2
  let v := FieldElement51.sub
    (FieldElement51.mul (FieldElement51.negate Constants.EDWARDS_D)
      (FieldElement51.square u1)) u2_sqr
  let root := FieldElement51.invsqrt (FieldElement51.mul v u2_sqr)
  let ok := root.1
  let I := root.2
  let Dx := FieldElement51.mul I u2
  let Dy := FieldElement51.mul I (FieldElement51.mul Dx v)
  let x := FieldElement51.mul (FieldElement51.add s s) Dx
  let x := FieldElement51.conditionalNegate x (FieldElement51.is_negative x)
  let y := FieldElement51.mul u1 Dy
  let t := FieldElement51.mul x y
  (ok, FieldElement51.is_negative t, FieldElement51.is_zero y, ⟨⟨x, y, one, t⟩⟩)

/-- Source decompression preserves both rejection stages and the square-root success flag. -/
def decompress (bytes : Vector UInt8 32) : Option RistrettoPoint :=
  let (canonical, negative, s) := decompressStep1 bytes
  if !canonical || negative then none
  else
    let (ok, negativeT, zeroY, result) := decompressStep2 s
    if !ok || negativeT || zeroY then none else some result

/-- Source compression, including rotation, conditional signs and canonical byte packing. -/
def compress (a : RistrettoPoint) : Vector UInt8 32 :=
  let X := a.point.X
  let Y := a.point.Y
  let Z := a.point.Z
  let T := a.point.T
  let u1 := FieldElement51.mul (FieldElement51.add Z Y) (FieldElement51.sub Z Y)
  let u2 := FieldElement51.mul X Y
  let (_, invsqrt) := FieldElement51.invsqrt
    (FieldElement51.mul u1 (FieldElement51.square u2))
  let i1 := FieldElement51.mul invsqrt u1
  let i2 := FieldElement51.mul invsqrt u2
  let zInv := FieldElement51.mul i1 (FieldElement51.mul i2 T)
  let iX := FieldElement51.mul X Constants.SQRT_M1
  let iY := FieldElement51.mul Y Constants.SQRT_M1
  let enchanted := FieldElement51.mul i1 Constants.INVSQRT_A_MINUS_D
  let rotate := FieldElement51.is_negative (FieldElement51.mul T zInv)
  let X := FieldElement51.conditionalSelect X iY rotate
  let Y := FieldElement51.conditionalSelect Y iX rotate
  let denominator := FieldElement51.conditionalSelect i2 enchanted rotate
  let Y := FieldElement51.conditionalNegate Y
    (FieldElement51.is_negative (FieldElement51.mul X zInv))
  let s := FieldElement51.mul denominator (FieldElement51.sub Z Y)
  let s := FieldElement51.conditionalNegate s (FieldElement51.is_negative s)
  FieldElement51.as_bytes s

/-- Source Ristretto multiplication delegates to the selected Edwards backend. -/
def vartimeMultiscalarMul (scalars : Vector Scalar.Value 3)
    (points : Vector RistrettoPoint 3) : RistrettoPoint :=
  ⟨Straus.vartimeMultiscalarMul scalars (points.map RistrettoPoint.point)⟩

end RistrettoPoint

end Solanalib.Specs.Curve25519Dalek
