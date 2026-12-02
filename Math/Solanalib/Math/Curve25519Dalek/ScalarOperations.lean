import Solanalib.Math.Curve25519Dalek.ScalarReduction

/-!
# Addition, subtraction and multiplication of direct Dalek scalars

The addition carry accounting and double Montgomery cancellation adapt the existing Dalek
proofs to the direct functions. Addition and subtraction expose their actual integer intervals
before specializing to canonical inputs. Multiplication accepts every stored 32-byte input:
the byte representation itself supplies the bound for the first Montgomery reduction.
-/

namespace Solanalib.Math.Curve25519Dalek

open Solanalib.Specs.Curve25519Dalek

set_option exponentiation.threshold 520

/-- The source carry chain followed by one subtraction is sufficient whenever the input
sum is below twice the group order. Neither operand separately needs to be canonical. -/
theorem scalar52_add_value_of_sum_lt (a b : Scalar52) (ha : a.WF) (hb : b.WF)
    (sumBound : Scalar52_as_Nat a + Scalar52_as_Nat b < 2 * L) :
    Scalar52_as_Nat (Scalar52.add a b) < L ∧
      (Scalar52_as_Nat (Scalar52.add a b) : ZMod L) =
        (Scalar52_as_Nat a : ZMod L) + (Scalar52_as_Nat b : ZMod L) := by
  generalize hc0 : Scalar52.carryStep a.limbs[0] b.limbs[0] 0 = c0
  have h0 := scalar52_carryStep_spec a.limbs[0] b.limbs[0] 0
    (ha 0) (hb 0) (by decide : 0 < 2^53)
  rw [hc0] at h0
  generalize hc1 : Scalar52.carryStep a.limbs[1] b.limbs[1] c0 = c1
  have h1 := scalar52_carryStep_spec a.limbs[1] b.limbs[1] c0 (ha 1) (hb 1) h0.1
  rw [hc1] at h1
  generalize hc2 : Scalar52.carryStep a.limbs[2] b.limbs[2] c1 = c2
  have h2 := scalar52_carryStep_spec a.limbs[2] b.limbs[2] c1 (ha 2) (hb 2) h1.1
  rw [hc2] at h2
  generalize hc3 : Scalar52.carryStep a.limbs[3] b.limbs[3] c2 = c3
  have h3 := scalar52_carryStep_spec a.limbs[3] b.limbs[3] c2 (ha 3) (hb 3) h2.1
  rw [hc3] at h3
  generalize hc4 : Scalar52.carryStep a.limbs[4] b.limbs[4] c3 = c4
  have h4 := scalar52_carryStep_spec a.limbs[4] b.limbs[4] c3 (ha 4) (hb 4) h3.1
  rw [hc4] at h4
  let sum := Scalar52.ofLimbs (Scalar52.low c0) (Scalar52.low c1) (Scalar52.low c2)
    (Scalar52.low c3) (Scalar52.low c4)
  have sumWf : sum.WF := Scalar52.ofLimbs_low_wf c0 c1 c2 c3 c4
  have total : Scalar52_as_Nat sum + R * (c4 / 2^52) =
      Scalar52_as_Nat a + Scalar52_as_Nat b := by
    as_aux_lemma =>
      clear hc0 hc1 hc2 hc3 hc4 ha hb sumBound sumWf
      simp only [sum, scalar52_value_eq, Scalar52.ofLimbs, Vector.getElem_mk,
        List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ, R]
      omega
  have sumValue : Scalar52_as_Nat sum = Scalar52_as_Nat a + Scalar52_as_Nat b := by
    have radixBound : 2 * L < R := by decide +kernel
    have carryZero : c4 / 2^52 = 0 := by
      dsimp only [L, R] at total sumBound
      omega
    simpa only [carryZero, Nat.mul_zero, Nat.add_zero] using total
  have source : Scalar52.add a b = Scalar52.sub sum Scalar52.L := by
    simp only [Scalar52.add, hc0, hc1, hc2, hc3, hc4, sum]
  have difference := scalar52_sub_order_value sum sumWf (by rw [sumValue]; exact sumBound)
  rw [source]
  refine ⟨difference.1, ?_⟩
  rw [difference.2, sumValue, Nat.cast_add]

/-- Canonical scalar operands satisfy the exact interval required by direct addition. -/
theorem scalar52_add_value (a b : Scalar52) (ha : a.WF) (hb : b.WF)
    (aCanonical : Scalar52_as_Nat a < L) (bCanonical : Scalar52_as_Nat b < L) :
    Scalar52_as_Nat (Scalar52.add a b) < L ∧
      (Scalar52_as_Nat (Scalar52.add a b) : ZMod L) =
        (Scalar52_as_Nat a : ZMod L) + (Scalar52_as_Nat b : ZMod L) :=
  scalar52_add_value_of_sum_lt a b ha hb (by omega)

/-- Both source Montgomery reductions cancel their radix factors. The total input bound
belongs to the first reduction; the second one derives its bound from the first result. -/
theorem scalar52_mul_value (a b : Scalar52) (ha : a.WF) (hb : b.WF)
    (productBound : Scalar52_as_Nat a * Scalar52_as_Nat b < R * L) :
    Scalar52_as_Nat (Scalar52.mul a b) < L ∧
      (Scalar52_as_Nat (Scalar52.mul a b) : ZMod L) =
        (Scalar52_as_Nat a : ZMod L) * (Scalar52_as_Nat b : ZMod L) := by
  let ab := Scalar52.montgomery_mul a b
  have first := scalar52_montgomery_mul_value a b ha hb productBound
  have abWf : ab.WF := Scalar52.montgomery_reduce_wf _
  have secondBound : Scalar52_as_Nat ab * Scalar52_as_Nat Scalar52.RR < R * L :=
    Nat.mul_lt_mul_of_lt_of_lt (scalar52_value_bounded ab abWf) scalar52_rr_canonical
  have second := scalar52_montgomery_mul_value ab Scalar52.RR abWf scalar52_rr_wf
    secondBound
  have rrField : (Scalar52_as_Nat Scalar52.RR : ZMod L) = (R : ZMod L)^2 := by
    rw [scalar52_rr_eq]
    simp
  change Scalar52_as_Nat (Scalar52.montgomery_mul ab Scalar52.RR) < L ∧ _
  refine ⟨second.1, ?_⟩
  apply mul_right_cancel₀ scalar_radix_ne_zero
  change (Scalar52_as_Nat (Scalar52.montgomery_mul ab Scalar52.RR) : ZMod L) * R = _
  calc
    (Scalar52_as_Nat (Scalar52.montgomery_mul ab Scalar52.RR) : ZMod L) * R =
        (Scalar52_as_Nat ab : ZMod L) * (Scalar52_as_Nat Scalar52.RR : ZMod L) := second.2
    _ = (Scalar52_as_Nat ab : ZMod L) * (R : ZMod L)^2 := by rw [rrField]
    _ = ((Scalar52_as_Nat ab : ZMod L) * R) * R := by ring
    _ = ((Scalar52_as_Nat a : ZMod L) * (Scalar52_as_Nat b : ZMod L)) * R := by
      rw [first.2]

/-- Packing the direct sum preserves its field value under the actual source sum bound. -/
theorem scalar_add_result_of_sum_lt (a b : Scalar.Value)
    (sumBound : scalarBytesNat a + scalarBytesNat b < 2 * L) :
    scalarBytesNat (Scalar.add a b) < L ∧
      scalarToField (Scalar.add a b) = scalarToField a + scalarToField b := by
  have sum := scalar52_add_value_of_sum_lt (Scalar.unpack a) (Scalar.unpack b)
    (scalar52_from_bytes_wf a.bytes) (scalar52_from_bytes_wf b.bytes)
    (by simpa only [scalar_unpack_value] using sumBound)
  have packed := scalar_pack_value (Scalar52.add (Scalar.unpack a) (Scalar.unpack b))
    (Scalar52.add_wf _ _) sum.1
  change scalarBytesNat (Scalar.pack (Scalar52.add (Scalar.unpack a) (Scalar.unpack b))) < L ∧ _
  refine ⟨by rw [packed]; exact sum.1, ?_⟩
  change (scalarBytesNat (Scalar.pack (Scalar52.add (Scalar.unpack a) (Scalar.unpack b))) :
    ZMod L) = _
  rw [packed, sum.2, scalar_unpack_value, scalar_unpack_value]
  rfl

/-- Canonical inputs have the expected direct addition field value. -/
theorem scalar_add_value (a b : Scalar.Value) (ha : a.WF) (hb : b.WF) :
    scalarToField (Scalar.add a b) = scalarToField a + scalarToField b := by
  have aBound := (scalar_wf_iff_canonical a).mp ha
  have bBound := (scalar_wf_iff_canonical b).mp hb
  exact (scalar_add_result_of_sum_lt a b (by omega)).2

/-- Direct addition produces a canonical scalar whenever the inputs are canonical. -/
theorem scalar_add_wf (a b : Scalar.Value) (ha : a.WF) (hb : b.WF) :
    (Scalar.add a b).WF := by
  have aBound := (scalar_wf_iff_canonical a).mp ha
  have bBound := (scalar_wf_iff_canonical b).mp hb
  exact (scalar_wf_iff_canonical _).mpr (scalar_add_result_of_sum_lt a b (by omega)).1

/-- The direct subtraction works on its exact integer interval, which is wider than
requiring each operand to be canonical separately. -/
theorem scalar_sub_result_of_interval (a b : Scalar.Value)
    (lower : scalarBytesNat b ≤ scalarBytesNat a + L)
    (upper : scalarBytesNat a < scalarBytesNat b + L) :
    scalarBytesNat (Scalar.sub a b) < L ∧
      scalarToField (Scalar.sub a b) = scalarToField a - scalarToField b := by
  have difference := scalar52_sub_value (Scalar.unpack a) (Scalar.unpack b)
    (scalar52_from_bytes_wf a.bytes) (scalar52_from_bytes_wf b.bytes)
    (by simpa only [scalar_unpack_value] using lower)
    (by simpa only [scalar_unpack_value] using upper)
  have packed := scalar_pack_value (Scalar52.sub (Scalar.unpack a) (Scalar.unpack b))
    (Scalar52.sub_wf _ _) difference.1
  change scalarBytesNat (Scalar.pack (Scalar52.sub (Scalar.unpack a) (Scalar.unpack b))) < L ∧ _
  refine ⟨by rw [packed]; exact difference.1, ?_⟩
  change (scalarBytesNat (Scalar.pack (Scalar52.sub (Scalar.unpack a) (Scalar.unpack b))) :
    ZMod L) = _
  rw [packed, difference.2, scalar_unpack_value, scalar_unpack_value]
  rfl

/-- Canonical scalar inputs satisfy the interval required by the direct subtraction. -/
theorem scalar_sub_value (a b : Scalar.Value) (ha : a.WF) (hb : b.WF) :
    scalarToField (Scalar.sub a b) = scalarToField a - scalarToField b := by
  have aBound := (scalar_wf_iff_canonical a).mp ha
  have bBound := (scalar_wf_iff_canonical b).mp hb
  exact (scalar_sub_result_of_interval a b (by omega) (by omega)).2

/-- Direct subtraction returns a canonical scalar on canonical operands. -/
theorem scalar_sub_wf (a b : Scalar.Value) (ha : a.WF) (hb : b.WF) :
    (Scalar.sub a b).WF := by
  have aBound := (scalar_wf_iff_canonical a).mp ha
  have bBound := (scalar_wf_iff_canonical b).mp hb
  exact (scalar_wf_iff_canonical _).mpr
    (scalar_sub_result_of_interval a b (by omega) (by omega)).1

/-- Every pair of stored scalars meets the Montgomery product bound. This follows from
their 32-byte size and does not require canonicality or a cleared high bit. -/
theorem scalar_unpack_product_bound (a b : Scalar.Value) :
    Scalar52_as_Nat (Scalar.unpack a) * Scalar52_as_Nat (Scalar.unpack b) < R * L := by
  rw [scalar_unpack_value, scalar_unpack_value, scalar_bytes_value, scalar_bytes_value]
  have byteBound := Nat.mul_lt_mul_of_lt_of_lt (bytesNat_bound a.bytes) (bytesNat_bound b.bytes)
  norm_num only [Nat.reduceMul] at byteBound
  exact Nat.lt_trans byteBound (by decide +kernel : 2^256 * 2^256 < R * L)

/-- The direct double Montgomery multiplication accepts arbitrary stored scalar bytes. -/
theorem scalar_mul_result (a b : Scalar.Value) :
    scalarBytesNat (Scalar.mul a b) < L ∧
      scalarToField (Scalar.mul a b) = scalarToField a * scalarToField b := by
  have product := scalar52_mul_value (Scalar.unpack a) (Scalar.unpack b)
    (scalar52_from_bytes_wf a.bytes) (scalar52_from_bytes_wf b.bytes)
    (scalar_unpack_product_bound a b)
  have packed := scalar_pack_value (Scalar52.mul (Scalar.unpack a) (Scalar.unpack b))
    (Scalar52.mul_wf _ _) product.1
  change scalarBytesNat (Scalar.pack (Scalar52.mul (Scalar.unpack a) (Scalar.unpack b))) < L ∧ _
  refine ⟨by rw [packed]; exact product.1, ?_⟩
  change (scalarBytesNat (Scalar.pack (Scalar52.mul (Scalar.unpack a) (Scalar.unpack b))) :
    ZMod L) = _
  rw [packed, product.2, scalar_unpack_value, scalar_unpack_value]
  rfl

/-- Direct scalar multiplication has the expected field value without input preconditions. -/
theorem scalar_mul_value (a b : Scalar.Value) :
    scalarToField (Scalar.mul a b) = scalarToField a * scalarToField b :=
  (scalar_mul_result a b).2

/-- Direct scalar multiplication canonicalizes its result for all stored inputs. -/
theorem scalar_mul_wf (a b : Scalar.Value) : (Scalar.mul a b).WF :=
  (scalar_wf_iff_canonical _).mpr (scalar_mul_result a b).1

/-- The stored zero scalar denotes zero in the certified scalar field. -/
theorem scalar_zero_value : scalarToField Scalar.ZERO = 0 := by decide +kernel

/-- The literal source zero satisfies canonical scalar decoding. -/
theorem scalar_zero_wf : Scalar.ZERO.WF :=
  (scalar_wf_iff_canonical _).mpr (by decide +kernel)

/-- The literal source one satisfies canonical scalar decoding. -/
theorem scalar_one_wf : Scalar.ONE.WF :=
  (scalar_wf_iff_canonical _).mpr (by decide +kernel)

end Solanalib.Math.Curve25519Dalek
