module

public import Solanalib.Specs.Curve25519Dalek.FieldElement51

@[expose] public section

/-!
# Direct common field operations

Functional transcription of the common `src/field.rs` operations in curve25519-dalek 4.1.3,
instantiated at its serial u64 backend. Exponentiation retains the exact addition chain.
Subtle `Choice` values use their valid Boolean interpretation; no timing property is claimed.
-/

namespace Solanalib.Specs.Curve25519Dalek

namespace Constants

/-- The source Edwards curve parameter in the selected limb representation. -/
def EDWARDS_D : FieldElement51 :=
  FieldElement51.ofLimbs 929955233495203 466365720129213 1662059464998953
    2033849074728123 1442794654840575

/-- The source doubled Edwards curve parameter. -/
def EDWARDS_D2 : FieldElement51 :=
  FieldElement51.ofLimbs 1859910466990425 932731440258426 1072319116312658
    1815898335770999 633789495995903

/-- The source square root of minus one used in decoding. -/
def SQRT_M1 : FieldElement51 :=
  FieldElement51.ofLimbs 1718705420411056 234908883556509 2233514472574048
    2117202627021982 765476049583133

/-- The source inverse square root used in Ristretto compression. -/
def INVSQRT_A_MINUS_D : FieldElement51 :=
  FieldElement51.ofLimbs 278908739862762 821645201101625 8113234426968
    1777959178193151 2118520810568447

end Constants

namespace FieldElement51

/-- Source constant-time equality has the value of canonical byte comparison. -/
def ct_eq (a b : FieldElement51) : Bool := as_bytes a == as_bytes b

/-- Source negativity is the low bit of the canonical first byte. -/
def is_negative (a : FieldElement51) : Bool := ((as_bytes a)[0] &&& 1) == 1

/-- Source zero testing compares the canonical bytes to the all-zero string. -/
def is_zero (a : FieldElement51) : Bool := as_bytes a == Vector.replicate 32 (0 : UInt8)

/-- The source blanket conditional-negation operation returns the selected replacement. -/
def conditionalNegate (a : FieldElement51) (choice : Bool) : FieldElement51 :=
  conditionalSelect a (negate a) choice

/-- The exact source addition chain producing `(a^(2^250 - 1), a^11)`. -/
def pow22501 (a : FieldElement51) : FieldElement51 × FieldElement51 :=
  let t0 := square a
  let t1 := square (square t0)
  let t2 := mul a t1
  let t3 := mul t0 t2
  let t4 := square t3
  let t5 := mul t2 t4
  let t6 := pow2k t5 5
  let t7 := mul t6 t5
  let t8 := pow2k t7 10
  let t9 := mul t8 t7
  let t10 := pow2k t9 20
  let t11 := mul t10 t9
  let t12 := pow2k t11 10
  let t13 := mul t12 t7
  let t14 := pow2k t13 50
  let t15 := mul t14 t13
  let t16 := pow2k t15 100
  let t17 := mul t16 t15
  let t18 := pow2k t17 50
  let t19 := mul t18 t13
  (t19, t3)

/-- Source inversion completes the same addition chain; zero remains zero. -/
def invert (a : FieldElement51) : FieldElement51 :=
  let (t19, t3) := pow22501 a
  let t20 := pow2k t19 5
  mul t20 t3

/-- The source exponent `(p - 5) / 8` used by the square-root computation. -/
def pow_p58 (a : FieldElement51) : FieldElement51 :=
  let (t19, _) := pow22501 a
  let t20 := pow2k t19 2
  mul a t20

/-- Source ratio square root, including both sign corrections and Boolean result. -/
def sqrt_ratio_i (u v : FieldElement51) : Bool × FieldElement51 :=
  let v3 := mul (square v) v
  let v7 := mul (square v3) v
  let r := mul (mul u v3) (pow_p58 (mul u v7))
  let check := mul v (square r)
  let i := Constants.SQRT_M1
  let correct_sign_sqrt := ct_eq check u
  let flipped_sign_sqrt := ct_eq check (negate u)
  let flipped_sign_sqrt_i := ct_eq check (mul (negate u) i)
  let r_prime := mul i r
  let r := conditionalSelect r r_prime (flipped_sign_sqrt || flipped_sign_sqrt_i)
  let r := conditionalNegate r (is_negative r)
  (correct_sign_sqrt || flipped_sign_sqrt, r)

/-- The source inverse-square-root wrapper is a ratio with numerator one. -/
def invsqrt (a : FieldElement51) : Bool × FieldElement51 := sqrt_ratio_i ONE a

end FieldElement51

end Solanalib.Specs.Curve25519Dalek
