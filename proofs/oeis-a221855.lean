import OMAStatements.S_oeis_a221855
import Mathlib

namespace OMAOrbit

open Finset OMA.S_oeis_a221855

/-- Orbit count of multiplication by `c` on `ZMod N`. -/
theorem card_orbits {N : ℕ} [NeZero N] (c : ℕ) (hc : c.Coprime N) :
    Nat.card (MulAction.orbitRel.Quotient (Subgroup.zpowers (ZMod.unitOfCoprime c hc)) (ZMod N))
      = ∑ m ∈ N.divisors, m.totient / orderOf (c : ZMod m) := by
  classical
  let g : MulAction.orbitRel.Quotient (Subgroup.zpowers (ZMod.unitOfCoprime c hc)) (ZMod N) → ℕ :=
    Quotient.lift addOrderOf fun _ b ⟨σ, h⟩ =>
      h ▸ (DistribMulAction.toAddEquiv (ZMod N) σ).addOrderOf_eq b
  rw [Nat.card_eq_fintype_card, ← card_univ, card_eq_sum_card_fiberwise (f := g) (t := N.divisors)
    fun q _ => Quotient.inductionOn' q fun x => Nat.mem_divisors.2
      ⟨by simpa [g] using addOrderOf_dvd_card (x := x), NeZero.ne N⟩]
  refine sum_congr rfl fun m hm => ?_
  have h : #{x : ZMod N | addOrderOf x = m} = #{q | g q = m} * orderOf (c : ZMod m) := by
    rw [card_eq_sum_card_fiberwise (f := Quotient.mk'') (t := {q | g q = m})
      fun x hx => by simpa [g] using hx]
    refine sum_const_nat fun q => Quotient.inductionOn' q fun x hx => ?_
    replace hx : addOrderOf x = m := by simpa [g] using hx
    have e : Nat.card (MulAction.orbit (Subgroup.zpowers (ZMod.unitOfCoprime c hc)) x)
        = orderOf (c : ZMod (addOrderOf x)) := by
      rw [Nat.card_congr (MulAction.orbitZPowersEquiv _ x), Nat.card_zmod]
      refine Function.minimalPeriod_eq_minimalPeriod_iff.2 fun k => ?_
      have := nsmul_eq_nsmul_iff_modEq (x := x) (m := 1) (n := c ^ k)
      rw [← ZMod.natCast_eq_natCast_iff] at this
      simpa [Function.IsPeriodicPt, Function.IsFixedPt, smul_iterate, Units.smul_def] using this
    subst hx
    rw [← e]
    refine (Nat.subtype_card _ fun a => ?_).symm
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨fun h => Quotient.exact' h.2, fun h => ⟨congrArg g (Quotient.sound' h), Quotient.sound' h⟩⟩
  rw [IsAddCyclic.card_addOrderOf_eq_totient (by simpa using Nat.dvd_of_mem_divisors hm)] at h
  rw [h, Nat.mul_div_cancel]
  exact Nat.pos_of_mul_pos_left (h ▸ Nat.totient_pos.2 (Nat.pos_of_mem_divisors hm))

theorem o2 (i : ℕ) : orderOf (13 : ZMod (2 ^ i)) = 2 ^ (i - 2) := by
  match i with
  | 0 => exact orderOf_eq_one_iff.2 (by decide)
  | 1 => exact orderOf_eq_one_iff.2 (by decide)
  | n + 2 =>
    have h := ZMod.orderOf_one_add_four_mul 3 (by decide) n
    rwa [show (1 + 4 * (3 : ℤ) : ZMod (2 ^ (n + 2))) = 13 by norm_num] at h

theorem o5 (l : ℕ) : orderOf (13 : ZMod (5 ^ (l + 1))) = 4 * 5 ^ l := by
  have h4 : 4 ∣ orderOf (13 : ZMod (5 ^ (l + 1))) := by
    have h := orderOf_map_dvd (ZMod.castHom (dvd_pow_self 5 l.succ_ne_zero) (ZMod 5)).toMonoidHom 13
    rwa [RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, map_ofNat,
      show orderOf (13 : ZMod 5) = 4 from (orderOf_eq_iff four_pos).2 (by decide)] at h
  have h := ZMod.orderOf_one_add_mul_prime Nat.prime_five (by decide) 5712 (by decide) l
  rw [show (1 + (5 : ℕ) * (5712 : ℤ) : ZMod (5 ^ (l + 1))) = 13 ^ 4 by norm_num,
    orderOf_pow_of_dvd four_ne_zero h4] at h
  omega

theorem term13 (i j : ℕ) :
    (2 ^ i * 5 ^ j).totient / orderOf (13 : ZMod (2 ^ i * 5 ^ j))
      = 2 ^ min (i - 1) (if j = 0 then 1 else 3) := by
  have t : (2 ^ i).totient = 2 ^ (i - 1) := by
    cases i <;> simp [Nat.totient_prime_pow_succ Nat.prime_two]
  cases j with
  | zero =>
    rw [pow_zero, mul_one, t, o2, Nat.pow_div (by omega) two_pos, if_pos rfl]
    congr 1; omega
  | succ l =>
    have hcop : (2 ^ i).Coprime (5 ^ (l + 1)) := Nat.Coprime.pow _ _ (by norm_num)
    have h : orderOf (13 : ZMod (2 ^ i * 5 ^ (l + 1))) = Nat.lcm (2 ^ (i - 2)) (4 * 5 ^ l) := by
      rw [← o2, ← o5]
      simpa [Prod.orderOf, map_ofNat] using (MulEquiv.orderOf_eq (ZMod.chineseRemainder hcop).toMulEquiv 13).symm
    rw [h, Nat.totient_mul hcop, t, Nat.totient_prime_pow_succ Nat.prime_five, if_neg l.succ_ne_zero,
      show 5 - 1 = 4 from rfl]
    rcases le_total i 4 with hi | hi
    · rw [Nat.lcm_eq_right (show 2 ^ (i - 2) ∣ 4 * 5 ^ l from (pow_dvd_pow 2 (by omega : i - 2 ≤ 2)).mul_right _),
        min_eq_left (by omega)]
      apply Nat.div_eq_of_eq_mul_left (by positivity); ring
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
      rw [show 4 + k - 2 = 2 + k by omega, pow_add 2 2, show 2 ^ 2 = 4 from rfl, Nat.lcm_mul_left,
        Nat.Coprime.lcm_eq_mul (Nat.Coprime.pow _ _ (by norm_num)), min_eq_right (by omega),
        show 4 + k - 1 = 3 + k by omega]
      apply Nat.div_eq_of_eq_mul_left (by positivity); ring

theorem a_eq (n : ℕ) :
    a n = ((∑ i ∈ range (n + 1), (2 ^ min (i - 1) 1 + n * 2 ^ min (i - 1) 3) : ℕ) : ℤ) := by
  have : NeZero (10 ^ n) := ⟨by positivity⟩
  have hcop : (2 ^ n).Coprime (5 ^ n) := Nat.Coprime.pow _ _ (by norm_num)
  unfold a
  rw [card_orbits, show 10 ^ n = 2 ^ n * 5 ^ n from mul_pow 2 5 n, Nat.divisors_mul, Finset.mul_def,
    sum_image hcop.mul_injOn_divisors, sum_product]
  simp only [Nat.sum_divisors_prime_pow Nat.prime_two, Nat.sum_divisors_prime_pow Nat.prime_five,
    Nat.cast_ofNat, term13]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [sum_range_succ']
  simp [add_comm]

theorem a_closed (n : ℕ) (hn : 2 < n) : a n = 2 * (n : ℤ) * (4 * n - 7) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 3 + k := ⟨n - 3, by omega⟩
  rw [a_eq, show 3 + k + 1 = 4 + k by omega, sum_range_add]
  simp [sum_range_succ, show ∀ x, min (3 + x) 1 = 1 by omega]
  ring

end OMAOrbit

open Finset OMAOrbit OMA.S_oeis_a221855 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a221855.main := by
  have r : ∀ m, a (m + 6) = 3 * a (m + 5) - 3 * a (m + 4) + a (m + 3) := fun m => by
    simp (disch := omega) [a_closed]; ring
  refine ⟨a_closed, fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
    exact r m
  · ext k
    rw [show (X - 1) ^ 3 * series = X ^ 3 * series - C 3 * (X ^ 2 * series) + C 3 * (X ^ 1 * series)
          - series by simp only [map_ofNat]; ring,
      show (2 * X * (4 * X ^ 4 - 7 * X ^ 3 - 3 * X ^ 2 - 2) : PowerSeries ℤ)
          = C 8 * X ^ 5 - C 14 * X ^ 4 - C 6 * X ^ 3 - C 4 * X ^ 1 by simp only [map_ofNat]; ring]
    simp only [map_sub, map_add, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, series, coeff_mk]
    rcases k with _|_|_|_|_|_|m
    iterate 6 simp [a_eq, sum_range_succ]
    simp [r]
    ring
