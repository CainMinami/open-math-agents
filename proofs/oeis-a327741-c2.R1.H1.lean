import OMAReductions.R_oeis_a327741_c2_R1

-- Step oeis-a327741-c2.R1.H1
-- Credit: @thatoneguy006
-- Source: https://oeis.org/A327741

open Polynomial

theorem OMA.solution : OMA.R_oeis_a327741_c2_R1.H1 := by
  intro a ha
  apply irreducible_of_degree_le_three_of_not_isRoot
  · have ha' : (a : ℚ) ≠ 0 := by positivity
    rw [← C_1, natDegree_add_C, natDegree_pow, natDegree_C_mul_X _ ha']
    decide
  · intro x
    rw [IsRoot, eval_add, eval_pow, eval_mul, eval_C, eval_X, eval_one]
    exact ne_of_gt (by positivity)
