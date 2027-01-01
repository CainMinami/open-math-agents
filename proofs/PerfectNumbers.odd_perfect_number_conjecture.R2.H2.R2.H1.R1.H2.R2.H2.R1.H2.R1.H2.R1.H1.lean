import OMAReductions.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
For 1850 < D <= 3700, odd, not divisible by 3, and every prime divisor r of D
satisfying r^4 | D, together with D a square, forces D = 7^4 = 2401.
Indeed D = s^2 with 44 <= s <= 60; any prime divisor r of s satisfies
r^4 | s^2, hence r <= 7, and r is neither 2 nor 3, so r is 5 or 7; the only
such s in the interval is 49. Then sigma(7^4) = 2801 is prime and is 5 mod 12,
contradicting q | sigma D with q prime and q = 1 mod 12.
-/

namespace AuxOddPerfect3700

open Finset ArithmeticFunction

theorem core : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro D hlo hhi hodd h3 hfull hsq q hq hq12 hqσ hQD Y hY hYo hcop hYshape hnoq hYlt hqDY hsigeq
  rcases hsq with ⟨s, hsD⟩
  rw [hsD] at hlo hhi hodd h3 hfull
  have hslo : 44 ≤ s := by
    by_contra h
    have : s ≤ 43 := by omega
    nlinarith
  have hshi : s ≤ 60 := by
    by_contra h
    have : 61 ≤ s := by omega
    nlinarith
  have hsodd : s % 2 = 1 := by
    have h := Nat.odd_iff.mp hodd
    by_contra hne
    have h0 : s % 2 = 0 := by omega
    have : (s * s) % 2 = 0 := by simp [Nat.mul_mod, h0]
    omega
  have hfac : ∀ r : ℕ, r.Prime → r ∣ s → r = 5 ∨ r = 7 := by
    intro r hr hdvd
    have hdivD : r ∣ s * s := hdvd.mul_right s
    have hfour : r ^ 4 ∣ s * s := hfull r hr hdivD
    have hle4 : r ^ 4 ≤ s * s := Nat.le_of_dvd (by nlinarith) hfour
    have hs2le : s * s ≤ 3600 := by nlinarith
    have hrle7 : r ≤ 7 := by
      by_contra hgt
      have hr8 : 8 ≤ r := by omega
      have hpow : 8 ^ 4 ≤ r ^ 4 := Nat.pow_le_pow_left hr8 4
      norm_num at hpow
      omega
    have hrge5 : 5 ≤ r := by
      have h2 := hr.two_le
      have hr2 : r ≠ 2 := by
        intro h
        have h2s : 2 ∣ s := h ▸ hdvd
        have h2ss : 2 ∣ s * s := h2s.mul_right s
        have h0 : (s * s) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp h2ss
        have h1 := Nat.odd_iff.mp hodd
        omega
      have hr3 : r ≠ 3 := by
        intro h
        have h3s : 3 ∣ s := h ▸ hdvd
        exact h3 (h3s.mul_right s)
      by_contra hlt
      have hle4 : r ≤ 4 := by omega
      have hcases : r = 2 ∨ r = 3 ∨ r = 4 := by omega
      rcases hcases with h | h | h
      · exact hr2 h
      · exact hr3 h
      · rw [h] at hr
        norm_num at hr
    have hr567 : r = 5 ∨ r = 6 ∨ r = 7 := by omega
    rcases hr567 with h | h | h
    · exact Or.inl h
    · exact absurd (h ▸ hr) (by decide : ¬ Nat.Prime 6)
    · exact Or.inr h
  have hs49 : s = 49 := by
    interval_cases s
    · norm_num at hsodd
    · norm_num at h3
    · norm_num at hsodd
    · have h := hfac 47 (by decide : Nat.Prime 47) (by norm_num : (47:ℕ) ∣ 47)
      norm_num at h
    · norm_num at hsodd
    · rfl
    · norm_num at hsodd
    · norm_num at h3
    · norm_num at hsodd
    · have h := hfac 53 (by decide : Nat.Prime 53) (by norm_num : (53:ℕ) ∣ 53)
      norm_num at h
    · norm_num at hsodd
    · have h := hfac 11 (by decide : Nat.Prime 11) (by norm_num : (11:ℕ) ∣ 55)
      norm_num at h
    · norm_num at hsodd
    · norm_num at h3
    · norm_num at hsodd
    · have h := hfac 59 (by decide : Nat.Prime 59) (by norm_num : (59:ℕ) ∣ 59)
      norm_num at h
    · norm_num at hsodd
  have hD : D = 2401 := by rw [hsD, hs49]
  have hsig : sigma 1 2401 = 2801 := by
    have h7 : (2401 : ℕ) = 7 ^ 4 := by norm_num
    rw [h7, ArithmeticFunction.sigma_one_apply_prime_pow (by norm_num : Nat.Prime 7)]
    norm_num
  rw [hD, hsig] at hqσ
  have hp2801 : Nat.Prime 2801 := by norm_num
  have hqeq : q = 2801 := (Nat.prime_dvd_prime_iff_eq hq hp2801).mp hqσ
  rw [hqeq] at hq12
  norm_num at hq12

end AuxOddPerfect3700

open Finset ArithmeticFunction

theorem OMA.solution : OMA.R_PerfectNumbers_odd_perfect_number_conjecture_R2_H2_R2_H1_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  exact AuxOddPerfect3700.core
