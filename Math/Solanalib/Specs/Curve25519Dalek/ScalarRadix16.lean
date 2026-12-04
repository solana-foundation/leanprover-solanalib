module

public import Solanalib.Specs.Curve25519Dalek.Scalar

@[expose] public section

/-!
# Direct radix-16 recoding

This follows `Scalar::as_radix_16` in curve25519-dalek 4.1.3. It first writes the two
nibbles of each byte, then performs the 63 source carry steps in ascending order.
Signed-byte casts and arithmetic retain their wrapping interpretation. As in the other
returned-value models, the source debug assertion is a proof precondition rather than
an additional run-time branch.
-/

namespace Solanalib.Specs.Curve25519Dalek.Scalar

/-- The source array of 64 signed radix-16 digits. -/
abbrev Radix16 := Vector Int 64

namespace Radix16

/-- The signed interpretation of a source `i8` cast or wrapping operation. -/
def signedByte (value : Int) : Int := (value + 128) % 256 - 128

/-- The source lower-nibble extraction and signed-byte cast. -/
def botHalf (byte : UInt8) : Int := signedByte ((byte.toNat >>> 0 &&& 15 : Nat) : Int)

/-- The source upper-nibble extraction and signed-byte cast. -/
def topHalf (byte : UInt8) : Int := signedByte ((byte.toNat >>> 4 &&& 15 : Nat) : Int)

/-- One source iteration writes both nibbles of byte `i`. -/
def nibbleStep (a : Value) (digits : Radix16) (i : Fin 32) : Radix16 :=
  let digits := digits.set (2 * i.val) (botHalf a.bytes[i.val]) (by omega)
  digits.set (2 * i.val + 1) (topHalf a.bytes[i.val]) (by omega)

/-- The first `count` source byte iterations, including the zero-initialized array. -/
def nibbles (a : Value) : Nat → Radix16
  | 0 => Vector.replicate 64 0
  | count + 1 =>
    let digits := nibbles a count
    if inRange : count < 32 then nibbleStep a digits ⟨count, inRange⟩ else digits

/-- One source carry step, retaining the signed shifts and the two array writes. -/
def recenterStep (digits : Radix16) (i : Fin 63) : Radix16 :=
  let current := digits[i.val]'(by omega)
  let carry := signedByte (current + 8) >>> (4 : Nat)
  let digits := digits.set i.val (signedByte (current - signedByte (carry <<< (4 : Nat))))
    (by omega)
  digits.set (i.val + 1) (signedByte (digits[i.val + 1]'(by omega) + carry)) (by omega)

/-- The first `count` ascending source carry iterations. -/
def recenter (digits : Radix16) : Nat → Radix16
  | 0 => digits
  | count + 1 =>
    let digits := recenter digits count
    if inRange : count < 63 then recenterStep digits ⟨count, inRange⟩ else digits

end Radix16

/-- Direct source `Scalar::as_radix_16`. -/
def as_radix_16 (a : Value) : Radix16 := Radix16.recenter (Radix16.nibbles a 32) 63

end Solanalib.Specs.Curve25519Dalek.Scalar
