import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R3_H1_R2
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R3.H1.R2.H2: hypothesis H2 of reduction ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R3.H1.R2
-- Credit: @Zauberio

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R3_H1_R2.H2 := by
  intro n A hn hSparse
  have h2ge2 : (2 : ℕ) ≤ 2 ^ (2 ^ (n - 1)) := by
    have h1 : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow _ _ (by decide)
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (2 ^ (n - 1)) := Nat.pow_le_pow_right (by decide) h1
  have hmul : A * 2 ≤ 2 ^ (2 ^ n) := (Nat.mul_le_mul_left A h2ge2).trans hSparse
  have hmulQ : (A : ℚ) * 2 ≤ (2 : ℚ) ^ (2 ^ n) := by exact_mod_cast hmul
  have hpos : (0 : ℚ) < (2 : ℚ) ^ (2 ^ n) := by positivity
  rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℚ) < 2)]
  linarith
