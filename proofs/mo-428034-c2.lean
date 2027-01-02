import OMAStatements.S_mo_428034_c2
import Mathlib

namespace OMA.P_mo_428034_c2

private lemma conj_pow_eq {G : Type*} [Group G] (x y : G) (h : x * y * x⁻¹ = y ^ 2) :
    ∀ k : ℕ, x ^ k * y * (x ^ k)⁻¹ = y ^ (2 ^ k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    calc x ^ (k + 1) * y * (x ^ (k + 1))⁻¹
        = x * (x ^ k * y * (x ^ k)⁻¹) * x⁻¹ := by group
      _ = x * y ^ (2 ^ k) * x⁻¹ := by rw [ih]
      _ = (x * y * x⁻¹) ^ (2 ^ k) := conj_pow.symm
      _ = (y ^ 2) ^ (2 ^ k) := by rw [h]
      _ = y ^ (2 ^ (k + 1)) := by rw [← pow_mul, mul_comm 2, ← pow_succ]

end OMA.P_mo_428034_c2

open OMA.P_mo_428034_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_428034_c2.main := by
  intro G _ _ n _ a hrel
  by_contra hnot
  push Not at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  have hS : ∃ p : ℕ, p.Prime ∧ ∃ i : ZMod n, p ∣ orderOf (a i) := by
    have hord : orderOf (a i₀) ≠ 1 := by
      intro h1
      exact hi₀ (orderOf_eq_one_iff.mp h1)
    exact ⟨(orderOf (a i₀)).minFac, Nat.minFac_prime hord, i₀, Nat.minFac_dvd _⟩
  let p := Nat.find hS
  have hp_spec : p.Prime ∧ ∃ i : ZMod n, p ∣ orderOf (a i) := Nat.find_spec hS
  have hp : p.Prime := hp_spec.1
  obtain ⟨i, hpi⟩ := hp_spec.2
  have hrel_i : a (i - 1) * a i * (a (i - 1))⁻¹ = a i ^ 2 := by
    simpa [sub_add_cancel] using hrel (i - 1)
  have hord_eq : orderOf (a i ^ 2) = orderOf (a i) := by
    rw [← hrel_i]
    exact (MulAut.conj (a (i - 1))).orderOf_eq (a i)
  have hp_ne2 : p ≠ 2 := by
    intro h2
    have h2dvd : 2 ∣ orderOf (a i) := h2 ▸ hpi
    have hpos : 0 < orderOf (a i) := orderOf_pos (a i)
    have hpow := orderOf_pow' (a i) (by decide : 2 ≠ 0)
    rw [Nat.gcd_eq_right h2dvd] at hpow
    rw [hord_eq] at hpow
    omega
  set m := orderOf (a (i - 1))
  have hpow_m := conj_pow_eq (a (i - 1)) (a i) hrel_i m
  rw [pow_orderOf_eq_one, one_mul, inv_one, mul_one] at hpow_m
  have hpow_sub : a i ^ (2 ^ m - 1) = 1 := by
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
    have h2 : a i ^ (2 ^ m - 1) * a i = 1 * a i := by
      rw [← pow_succ, Nat.sub_add_cancel h1, ← hpow_m, one_mul]
    exact mul_right_cancel h2
  have hdvd_ord : orderOf (a i) ∣ 2 ^ m - 1 := orderOf_dvd_of_pow_eq_one hpow_sub
  have hp_dvd : p ∣ 2 ^ m - 1 := dvd_trans hpi hdvd_ord
  have : Fact p.Prime := ⟨hp⟩
  have h2m_zmod : ((2 : ZMod p) ^ m) = 1 := by
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
    have hcast : (((2 ^ m - 1 : ℕ) : ZMod p)) = 0 :=
      (ZMod.natCast_eq_zero_iff (2 ^ m - 1) p).mpr hp_dvd
    rw [Nat.cast_sub h1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hcast
    exact hcast
  let d := orderOf (2 : ZMod p)
  have hd_dvd_m : d ∣ m := orderOf_dvd_of_pow_eq_one h2m_zmod
  have hd_ne1 : d ≠ 1 := by
    intro h1
    have h21 : (2 : ZMod p) = 1 := orderOf_eq_one_iff.mp h1
    have h0 : (1 : ZMod p) = 0 := by linear_combination h21
    exact one_ne_zero h0
  have hd_dvd_pm1 : d ∣ p - 1 := by
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h0
      have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
      have := Nat.le_of_dvd (by decide) hd2
      have := hp.two_le
      omega
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne)
  let q := d.minFac
  have hq_prime : q.Prime := Nat.minFac_prime hd_ne1
  have hq_dvd_d : q ∣ d := Nat.minFac_dvd d
  have hq_lt_p : q < p := by
    have hq_le : q ≤ p - 1 := Nat.le_of_dvd (by have := hp.two_le; omega) (dvd_trans hq_dvd_d hd_dvd_pm1)
    have := hp.two_le
    omega
  exact Nat.find_min hS hq_lt_p ⟨hq_prime, i - 1, dvd_trans hq_dvd_d hd_dvd_m⟩
