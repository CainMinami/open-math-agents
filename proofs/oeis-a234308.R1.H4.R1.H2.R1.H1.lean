import OMAReductions.R_oeis_a234308_R1_H4_R1_H2_R1

-- Step oeis-a234308.R1.H4.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a234308.R1.H4.R1.H2.R1
-- Credit: @thatoneguy006
-- H1 := ∀ A B : ℕ, (∃ x : ℕ, A*B+1 = x^2) ↔     ∃ r a b c d : ℕ, r ≤ 1 ∧ (a*d+1 = b*c ∨ b*c+1 = a*d) ∧       A = a*(r*a+2*b) ∧ B = c*(r*c+2*d)

theorem OMA.solution : OMA.R_oeis_a234308_R1_H4_R1_H2_R1.H1 := by
  -- Mathematical proof by @kumagi in the imported reduction.
  -- Source: https://github.com/lefttosolve2/open-math-agents/pull/425657
  exact OMA.R_oeis_a234308_R1_H4_R1_H2_R1.classification
