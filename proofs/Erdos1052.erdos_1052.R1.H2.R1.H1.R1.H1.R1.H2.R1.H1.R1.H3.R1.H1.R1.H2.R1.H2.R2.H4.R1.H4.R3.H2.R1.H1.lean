import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R3_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H4.R3.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H4.R3.H2.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 3896, so 2^3896 + 1 divides 2^a + 1.
-- Forced simple primes of n: 257 (prime factor of 2^3896 + 1); 6277 <- 75323 <- 451937 (prime factor of 2^3896 + 1).
-- Contradiction: 43 divides both 257 + 1 and 6277 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Helpers

/-- `a` is not an odd multiple of `3896` when a power of `3` is the only repeated odd prime power. -/
theorem k_d3896 {m e : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hd : 2 ^ 3896 + 1 ∣ 2 ^ m + 1) : False := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ e → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  rw [show (2 : ℕ) ^ 3896 = (2 ^ 200) ^ 19 * 2 ^ 96 by rw [← pow_mul, ← pow_add]] at hd
  have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 19 * 2 ^ 96 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
  have g257 : 257 ∈ P :=
    S2 257 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 257 (by norm_num))
  have g451937 : 451937 ∈ P :=
    S2 451937 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 451937 (by norm_num))
  have g75323 : 75323 ∈ P :=
    S1 75323 (by norm_num) (by norm_num) (hnz (by norm_num)) 451937 g451937 (by norm_num)
  have g6277 : 6277 ∈ P :=
    S1 6277 (by norm_num) (by norm_num) (hnz (by norm_num)) 75323 g75323 (by norm_num)
  exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 257 g257 6277 g6277 (by norm_num)
    (by norm_num)) (by norm_num)

end OMA.Helpers

theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R3_H2_R1.H1 := by
  refine ⟨0, fun n h hiff hcls => ?_⟩
  have hn0 := h.2.ne'
  obtain ⟨hP, E⟩ := kernel_balance_one h (Nat.mem_primeFactors.2 ⟨Nat.prime_three,
    (dvd_pow_self 3 two_ne_zero).trans ((hiff 3).2 rfl).2.2, hn0⟩) (by norm_num) fun r hr hr2 hr3 => by
    have hrp := Nat.prime_of_mem_primeFactors hr
    have := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    by_contra
    exact hr3 ((hiff r).1 ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).2 (by omega)⟩)
  exact (OMA.Helpers.k_d3896 hP E (two_pow_add_one_dvd_of_odd_mul (d := 3896)
    (by rwa [Nat.factorization_def n Nat.prime_two]))).elim
