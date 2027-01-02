import OMAReductions.R_oeis_a013597_R1_H2_R1

-- Step oeis-a013597.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a013597.R1.H2.R1
-- Credit: @chrisneeley
-- H1 := ∀ n L : ℕ, L^2 ≤ 2^n → L < 2^n →     Real.log ((2^n+L : ℕ).lcmUpto : ℝ) - Real.log ((2^n : ℕ).lcmUpto : ℝ) ≤       (((Ioc (2^n) (2^n+L)).filter Nat.Prime).card : ℝ) * Real.log ((2^n+L : ℕ) : ℝ) +       ∑ r ∈ (range (2*n+2)).filter (fun r => r.Prime ∧ ¬r ∣ n ∧ 3*r ≤ 2*n+1),         Real.log ((2^n+L : ℕ) : ℝ) / r

theorem OMA.solution : OMA.R_oeis_a013597_R1_H2_R1.H1 :=
  OMA.R_oeis_a013597_R1_H2_R1.count_transfer

