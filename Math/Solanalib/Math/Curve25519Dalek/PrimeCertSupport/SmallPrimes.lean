import Solanalib.Math.Curve25519Dalek.PrimeCertSupport.Pocklington

/-! The seven existing small-prime proofs used by the Dalek certificates. -/

namespace PrimeCert

theorem prime_2 : Nat.Prime 2 := Nat.prime_two
theorem prime_3 : Nat.Prime 3 := Nat.prime_three
theorem prime_5 : Nat.Prime 5 := pock% [2; (5, 2, 2^2)]
theorem prime_7 : Nat.Prime 7 := pock% [3; (7, 2, 3)]
theorem prime_17 : Nat.Prime 17 := pock% [2; (17, 3, 2^3)]
theorem prime_43 : Nat.Prime 43 := pock% [7; (43, 2, 7)]
theorem prime_73 : Nat.Prime 73 := pock% [3; (73, 2, 3^2)]

end PrimeCert
