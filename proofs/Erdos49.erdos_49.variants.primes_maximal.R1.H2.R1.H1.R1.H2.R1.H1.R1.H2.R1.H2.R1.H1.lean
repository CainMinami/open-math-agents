import OMAReductions.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib
-- Step Erdos49.erdos_49.variants.primes_maximal.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos49.erdos_49.variants.primes_maximal.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- H1 := ∀ n : ℕ, 451 < n → n ≤ 751 → ∃ r : ℕ, r.Prime ∧ n * (n - 1) < r ∧ r < n * n

theorem OMA.solution : OMA.R_Erdos49_erdos_49_variants_primes_maximal_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2
  have key : ∀ n < 752, 451 < n → ∃ d < 101, n * (n - 1) + 1 + d < n * n ∧
      (n * (n - 1) + 1 + d).Coprime (751).factorial := by decide +kernel
  obtain ⟨d, -, h, c⟩ := key n (by omega) h1
  have : 451 * 452 ≤ n * (n - 1) := by
    have : 452 ≤ n := by omega
    have : 451 ≤ n - 1 := by omega
    nlinarith
  refine ⟨_, ?_, by omega, h⟩
  by_contra h'
  have := (Nat.coprime_factorial_iff (by omega)).1 c
  have := Nat.minFac_sq_le_self (by omega) h'
  nlinarith
