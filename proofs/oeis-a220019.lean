import OMAStatements.S_oeis_a220019
import Mathlib

namespace OMAOrbit

open Finset

/-- Orbit count of multiplication by `c` on `ZMod N`. -/
theorem card_orbits {N : ℕ} [NeZero N] (c : ℕ) (hc : c.Coprime N) :
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers (ZMod.unitOfCoprime c hc)) (ZMod N))
      = ∑ m ∈ N.divisors, m.totient / orderOf (c : ZMod m) := by
  classical
  set u := ZMod.unitOfCoprime c hc with hu
  have hp : ∀ x : ZMod N, Fintype.card (MulAction.orbit (Subgroup.zpowers u) x)
      = orderOf (c : ZMod (addOrderOf x)) := fun x => by
    rw [← MulAction.minimalPeriod_eq_card]
    refine Nat.dvd_right_iff_eq.mp fun k => ?_
    rw [← MulAction.pow_smul_eq_iff_minimalPeriod_dvd, orderOf_dvd_iff_pow_eq_one, ← Nat.cast_pow,
      ← Nat.cast_one, ZMod.natCast_eq_natCast_iff, ← nsmul_eq_nsmul_iff_modEq, one_nsmul,
      nsmul_eq_mul, Nat.cast_pow, Units.smul_def, Units.val_pow_eq_pow_val, hu, ZMod.coe_unitOfCoprime,
      smul_eq_mul]
  apply Nat.cast_injective (R := ℚ)
  rw [Nat.card_eq_fintype_card, Fintype.card_eq_sum_ones, Nat.cast_sum, Nat.cast_sum]
  trans ∑ x : ZMod N, (orderOf (c : ZMod (addOrderOf x)) : ℚ)⁻¹
  · rw [← (MulAction.selfEquivSigmaOrbits (Subgroup.zpowers u) (ZMod N)).symm.sum_comp,
      Fintype.sum_sigma]
    refine sum_congr rfl fun ω _ => ?_
    have := (MulAction.nonempty_orbit (M := Subgroup.zpowers u) ω.out).to_subtype
    have h : ∀ y : MulAction.orbit (Subgroup.zpowers u) ω.out, orderOf (c : ZMod (addOrderOf y.1))
        = Fintype.card (MulAction.orbit (Subgroup.zpowers u) ω.out) := fun y => by
      rw [← hp, Fintype.card_congr (Equiv.setCongr (MulAction.orbit_eq_iff.mpr y.2))]
    change _ = ∑ y : MulAction.orbit (Subgroup.zpowers u) ω.out,
      (orderOf (c : ZMod (addOrderOf y.1)) : ℚ)⁻¹
    simp [h]
  · rw [← sum_fiberwise_of_maps_to' (s := univ) (t := N.divisors) (g := addOrderOf)
      (fun (x : ZMod N) _ => Nat.mem_divisors.mpr
        ⟨by simpa using addOrderOf_dvd_card (x := x), NeZero.ne N⟩)
      fun m => (orderOf (c : ZMod m) : ℚ)⁻¹]
    refine sum_congr rfl fun m hm => ?_
    have h := Nat.dvd_of_mem_divisors hm
    rw [sum_const, IsAddCyclic.card_addOrderOf_eq_totient (by simpa), nsmul_eq_mul,
      Nat.cast_div_charZero, div_eq_mul_inv]
    exact orderOf_dvd_of_pow_eq_one (by simpa using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.ModEq.pow_totient (hc.coprime_dvd_right h)))

theorem orderOf_two (i : ℕ) : orderOf (7 : ZMod (2 ^ i)) = 2 ^ max (min 1 (i - 1)) (i - 3) := by
  rcases i with _ | _ | _ | _ | k
  iterate 2 exact orderOf_eq_one_iff.mpr (by decide)
  iterate 2 exact orderOf_eq_prime_pow (p := 2) (n := 0) (by decide) (by decide)
  have h2 := orderOf_map_dvd (ZMod.castHom (pow_dvd_pow 2 (by omega : 2 ≤ k + 4)) (ZMod (2 ^ 2)) :
    ZMod (2 ^ (k + 4)) →* ZMod (2 ^ 2)) 7
  rw [MonoidHom.coe_coe, map_ofNat, show orderOf (7 : ZMod (2 ^ 2)) = 2 from
    orderOf_eq_prime (by decide) (by decide)] at h2
  have h := orderOf_pow_of_dvd two_ne_zero h2
  rw [show (7 : ZMod (2 ^ (k + 4))) ^ 2 = 1 + (2 : ℕ) ^ 4 * (3 : ℤ) by norm_num,
    ZMod.orderOf_one_add_mul_prime_pow Nat.prime_two 4 (by norm_num) (by norm_num) 3
      (by norm_num)] at h
  rw [show max (min 1 (k + 4 - 1)) (k + 4 - 3) = k + 1 by omega, pow_succ' 2 k, h]
  exact (Nat.mul_div_cancel' h2).symm

theorem orderOf_five (l : ℕ) : orderOf (7 : ZMod (5 ^ (l + 1))) = 4 * 5 ^ (l - 1) := by
  have h4 := orderOf_map_dvd (ZMod.castHom (dvd_pow_self 5 l.succ_ne_zero) (ZMod 5) :
    ZMod (5 ^ (l + 1)) →* ZMod 5) 7
  rw [MonoidHom.coe_coe, map_ofNat, show orderOf (7 : ZMod 5) = 4 from
    orderOf_eq_prime_pow (p := 2) (n := 1) (by decide) (by decide)] at h4
  have h := orderOf_pow_of_dvd four_ne_zero h4
  have e : orderOf ((7 : ZMod (5 ^ (l + 1))) ^ 4) = 5 ^ (l - 1) := by
    rcases l with _ | l
    · exact orderOf_eq_one_iff.mpr (by decide)
    · rw [show (7 : ZMod (5 ^ (l + 2))) ^ 4 = 1 + (5 : ℕ) ^ 2 * (96 : ℤ) by norm_num]
      exact ZMod.orderOf_one_add_mul_prime_pow Nat.prime_five 2 two_ne_zero (by norm_num) 96
        (by norm_num) l
  omega

theorem term7 (i j : ℕ) :
    (2 ^ i * 5 ^ j).totient / orderOf (7 : ZMod (2 ^ i * 5 ^ j))
      = if j = 0 then 2 ^ min 2 (i - 2) else 2 ^ min 4 (i - 1) * 5 ^ (j - 1 - (j - 2)) := by
  have hcop : (2 ^ i).Coprime (5 ^ j) := Nat.Coprime.pow _ _ (by norm_num)
  have h2 : (2 ^ i).totient = 2 ^ (i - 1) := by
    rcases i with _ | i <;> simp [Nat.totient_prime_pow_succ Nat.prime_two]
  rw [← MulEquiv.orderOf_eq (ZMod.chineseRemainder hcop).toMulEquiv 7, Nat.totient_mul hcop, h2]
  simp only [RingEquiv.toMulEquiv_eq_coe, RingEquiv.coe_toMulEquiv, map_ofNat, Prod.orderOf,
    Prod.fst_ofNat, Prod.snd_ofNat, orderOf_two]
  rcases j with _ | l
  · rw [show orderOf (7 : ZMod (5 ^ 0)) = 1 from orderOf_eq_one_iff.mpr (by decide),
      Nat.lcm_one_right, pow_zero, Nat.totient_one, mul_one, Nat.pow_div (by omega) two_pos,
      if_pos rfl]
    congr 1
    omega
  · have h : Nat.lcm (2 ^ max (min 1 (i - 1)) (i - 3)) (4 * 5 ^ (l - 1))
        = 2 ^ max 2 (i - 3) * 5 ^ (l - 1) := by
      rcases i with _ | _ | _ | _ | _ | k
      iterate 5 exact Nat.lcm_eq_right (Dvd.dvd.mul_right (by decide) _)
      rw [show max (min 1 (k + 5 - 1)) (k + 5 - 3) = k + 2 by omega,
        show max 2 (k + 5 - 3) = k + 2 by omega, show 2 ^ (k + 2) = 4 * 2 ^ k by ring,
        Nat.lcm_mul_left, (Nat.Coprime.pow _ _ (by norm_num : Nat.Coprime 2 5)).lcm_eq_mul,
        mul_assoc]
    rw [if_neg l.succ_ne_zero, orderOf_five, h, Nat.totient_prime_pow_succ Nat.prime_five]
    apply Nat.div_eq_of_eq_mul_left (by positivity)
    rw [mul_mul_mul_comm, ← pow_add, ← pow_add,
      show min 4 (i - 1) + max 2 (i - 3) = i - 1 + 2 by omega,
      show l + 1 - 1 - (l + 1 - 2) + (l - 1) = l by omega]
    ring

theorem a_closed (n : ℕ) (hn : 3 < n) :
    OMA.S_oeis_a220019.a n = 5 * (16 * (n : ℤ) ^ 2 - 60 * n + 37) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have : NeZero (10 ^ (m + 4)) := ⟨by positivity⟩
  unfold OMA.S_oeis_a220019.a
  rw [card_orbits 7, show (10 : ℕ) ^ (m + 4) = 2 ^ (m + 4) * 5 ^ (m + 4) from mul_pow 2 5 _,
    Nat.divisors_mul, Finset.mul_def, sum_image (by simpa using
      (Nat.Coprime.pow (m + 4) (m + 4) (by norm_num : Nat.Coprime 2 5)).mul_injOn_divisors),
    sum_product, Nat.sum_divisors_prime_pow Nat.prime_two]
  simp only [Nat.sum_divisors_prime_pow Nat.prime_five, Nat.cast_ofNat, term7]
  simp [sum_range_succ', Nat.min_def]
  ring

end OMAOrbit

open OMAOrbit in
theorem OMA.solution : type_of% @OMA.S_oeis_a220019.main := by
  refine ⟨a_closed, fun n hn => ?_⟩
  simp (disch := omega) only [a_closed, Nat.cast_sub]
  push_cast
  ring
