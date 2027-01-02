import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R3_H2_R1
import Mathlib

-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H4.R3.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R2.H4.R1.H4.R3.H2.R1
-- Credit: @ReSparkOS
-- The class is empty, so A = 0 works: a is an odd multiple of 4024, so 2^4024 + 1 divides 2^a + 1.
-- Forced simple primes of n: 43 <- 257 (prime factor of 2^4024 + 1); 2683 <- 16097 (prime factor of 2^4024 + 1).
-- Contradiction: 11 divides both 43 + 1 and 2683 + 1, while every odd prime other than 3 occurs
-- exactly once on the left of the balance equation.

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (kernel_balance_one facts prime_dvd_prime_pow zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R2_H4_R1_H4_R3_H2_R1.H2 := by
  refine ⟨0, fun n h hiff hcls => False.elim ?_⟩
  have hn0 := h.2.ne'
  have h3n := (dvd_pow_self 3 two_ne_zero).trans ((hiff 3).mpr rfl).2.2
  obtain ⟨hP, E⟩ := kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩) (by norm_num) fun r hr hr2 hr3 => by
      have hrp := Nat.prime_of_mem_primeFactors hr
      have := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
      have := mt (fun he => (hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he⟩) hr3
      omega
  have hd := two_pow_add_one_dvd_of_odd_mul (d := 4024) (m := n.factorization 2)
    (by rwa [Nat.factorization_def n Nat.prime_two])
  obtain ⟨S1, S2, S3, -⟩ := facts hP (prime_dvd_prime_pow (by norm_num : Nat.Prime 3)) E
  rw [show (2 : ℕ) ^ 4024 = (2 ^ 200) ^ 20 * 2 ^ 24 by rw [← pow_mul, ← pow_add]] at hd
  have g257 := S2 257 (by norm_num) (by norm_num) (by decide) (dvd_trans (by norm_num) hd)
  have g43 := S1 43 (by norm_num) (by norm_num) (by decide) 257 g257 (by norm_num)
  have g16097 := S2 16097 (by norm_num) (by norm_num) (by decide) (dvd_trans (by norm_num) hd)
  have g2683 := S1 2683 (by norm_num) (by norm_num) (by decide) 16097 g16097 (by norm_num)
  exact absurd (S3 11 (by norm_num) (by norm_num) (by decide) 43 g43 2683 g2683 (by norm_num)
    (by norm_num)) (by norm_num)
