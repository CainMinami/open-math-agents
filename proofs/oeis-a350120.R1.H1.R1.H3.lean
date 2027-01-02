import OMAReductions.R_oeis_a350120_R1_H1_R1

-- Credit: @sashaMSU
open Polynomial
theorem OMA.solution : OMA.R_oeis_a350120_R1_H1_R1.H3 := by
  intro A B D hA h
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [natDegree_quadratic (by positivity : (A : ℚ) ≠ 0)]
    decide
  intro x hx
  simp only [IsRoot, eval_add, eval_mul, eval_C, eval_pow, eval_X] at hx
  have hd : (B : ℚ)^2 + 147 = 4 * A * D := by exact_mod_cast h
  have he : (2 * (A : ℚ) * x + B)^2 = -147 := by
    linear_combination 4 * (A : ℚ) * hx + hd
  linarith [sq_nonneg (2 * (A : ℚ) * x + B)]
