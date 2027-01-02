import OMAReductions.R_oeis_a007497_R1_H3_R2_H2_R1_H2_R1
import Mathlib

open OMA.S_oeis_a007497 ArithmeticFunction

namespace Inert7497
theorem norm_div {q : ℕ} (hq : q.Prime) (hr : q % 3 = 2) (x y : ℤ)
    (hd : (q : ℤ) ∣ x^2 + x*y + y^2) : (q : ℤ) ∣ x ∧ (q : ℤ) ∣ y := by
  have : Fact q.Prime := ⟨hq⟩
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mpr hd
  push_cast at he
  have hy : (y : ZMod q) = 0 := by
    by_contra hne
    let u : ZMod q := (x : ZMod q) / y
    have hp : u^2 + u + 1 = 0 := by
      dsimp [u]
      field_simp
      linear_combination he
    have hu : u^3 = 1 := by linear_combination (u-1)*hp
    have hu0 : u ≠ 0 := by intro h; simp [h] at hu
    have hu1 : u = 1 := by
      have hl := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hu0)
      have hh := orderOf_dvd_iff_pow_eq_one.mpr hu
      have hc : Nat.Coprime 3 (q - 1) := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
      apply orderOf_eq_one_iff.mp
      apply Nat.dvd_one.mp
      rw [← hc.gcd_eq_one]
      exact Nat.dvd_gcd hh hl
    have hf : (3 : ZMod q) = 0 := by rw [hu1] at hp; linear_combination hp
    have hd3 := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using hf)
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hd3
    omega
  have hx : (x : ZMod q) = 0 := by simpa [hy] using he
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hx,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp hy⟩

theorem norm_even (q : ℕ) (hq : q.Prime) (hr : q % 3 = 2)
    (m : ℕ) (x y : ℤ) (hm : (m : ℤ) = x^2 + x*y + y^2) : Even (m.factorization q) := by
  induction m using Nat.strong_induction_on generalizing x y with
  | h m ih =>
    by_cases hz : m = 0
    · simp [hz]
    by_cases hd : q ∣ m
    · have hd' : (q : ℤ) ∣ x^2 + x*y + y^2 := by rw [← hm]; exact_mod_cast hd
      obtain ⟨⟨s, hs⟩, ⟨t, ht⟩⟩ := norm_div hq hr x y hd'
      have he : (m : ℤ) = (q : ℤ)^2 * (s^2 + s*t + t^2) := by rw [hm, hs, ht]; ring
      have hdiv : q^2 ∣ m := by
        exact_mod_cast (show (q : ℤ)^2 ∣ (m : ℤ) from ⟨_, he⟩)
      obtain ⟨b, hb⟩ := hdiv
      have hb0 : b ≠ 0 := by intro h; simp [h] at hb; contradiction
      have hlt : b < m := by
        have h2 := hq.two_le
        have hgt : 1 < q^2 := by nlinarith
        rw [hb]
        exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero hb0) hgt
      have hh : (b : ℤ) = s^2 + s*t + t^2 := by
        rw [hb, Nat.cast_mul, Nat.cast_pow] at he
        exact mul_left_cancel₀ (pow_ne_zero _ (by exact_mod_cast hq.ne_zero)) he
      have hi := ih b hlt s t hh
      rw [hb, Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hb0,
        Finsupp.add_apply, Nat.factorization_pow_self hq]
      exact Even.add (by decide) hi
    · simp [Nat.factorization_eq_zero_of_not_dvd hd]

end Inert7497

theorem OMA.solution : OMA.R_oeis_a007497_R1_H3_R2_H2_R1_H2_R1.H1 := by
  exact Inert7497.norm_even
