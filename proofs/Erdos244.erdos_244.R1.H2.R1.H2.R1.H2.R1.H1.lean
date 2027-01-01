import OMAReductions.R_Erdos244_erdos_244_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos244.erdos_244.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos244.erdos_244.R1.H2.R1.H2.R1.H2.R1
-- Credit: @chrisneeley
-- H1 := ∃ A : ℝ, 0 < A ∧ ∀ a b K e : ℕ, a ≠ b → 0 < K →     let d := max a b - min a b     (∏ p ∈ d.primeFactors with 2 < p, (1 + 1 / (p : ℝ))) ≤       exp (3 * e) * (1 + A * (log d / K + ∑ p ∈ Nat.primesLE K with p^e ≤ K,         if a % p = b % p then log p / p else 0))

theorem OMA.solution : OMA.R_Erdos244_erdos_244_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.R_Erdos244_erdos_244_R1_H2_R1_H2_R1_H2_R1.single_prime

