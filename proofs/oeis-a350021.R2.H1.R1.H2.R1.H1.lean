import OMAReductions.R_oeis_a350021_R2_H1_R1_H2_R1

-- Step oeis-a350021.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a350021.R2.H1.R1.H2.R1
-- Credit: @chrisneeley
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 450 → ¬ 4 ∣ n → ∃ w z s k : ℕ, 2 ^ k ≤ s ∧ 2 * n = 2 * w ^ 4 + s ^ 2 + (2 ^ k) ^ 2 + 2 * z ^ 2

theorem OMA.solution : OMA.R_oeis_a350021_R2_H1_R1_H2_R1.H1 :=
  OMA.R_oeis_a350021_R2_H1_R1_H2_R1.H1_holds

