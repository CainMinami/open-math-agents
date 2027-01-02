import OMAReductions.R_oeis_a350021_R2_H2_R1_H2_R1

-- Step oeis-a350021.R2.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a350021.R2.H2.R1.H2.R1
-- Credit: @chrisneeley
-- H1 := ∀ n : ℕ, 300 < n → n ≤ 450 → 4 ∣ n → ¬ 16 ∣ n → ∃ w z t j : ℕ, 2 ^ j ≤ t ∧ n = w ^ 4 + z ^ 2 + 2 * (t ^ 2 + (2 ^ j) ^ 2)

theorem OMA.solution : OMA.R_oeis_a350021_R2_H2_R1_H2_R1.H1 :=
  OMA.R_oeis_a350021_R2_H2_R1_H2_R1.H1_holds

