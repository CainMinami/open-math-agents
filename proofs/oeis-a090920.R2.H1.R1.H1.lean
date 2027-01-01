import OMAReductions.R_oeis_a090920_R2_H1_R1

-- Step oeis-a090920.R2.H1.R1.H1: hypothesis H1 of reduction oeis-a090920.R2.H1.R1
-- Credit: @chrisneeley
-- H1 := ∀ n z v r a b : ℕ, 1 < n → 0 < z → 0 < v →   2^a ≤ z^r → z^r * n^b ≤ v^r →     69 * (a : ℝ) * b * Real.log n ≤       100 * (r : ℝ)^2 * (Real.log z * (Real.log v - Real.log z))

theorem OMA.solution : OMA.R_oeis_a090920_R2_H1_R1.H1 :=
  OMA.R_oeis_a090920_R2_H1_R1.weight_bound

