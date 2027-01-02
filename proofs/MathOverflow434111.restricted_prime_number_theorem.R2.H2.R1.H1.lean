import OMAReductions.R_MathOverflow434111_restricted_prime_number_theorem_R2_H2_R1

-- Step MathOverflow434111.restricted_prime_number_theorem.R2.H2.R1.H1: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_MathOverflow434111_restricted_prime_number_theorem_R2_H2_R1.H1 := by
  intro v0
  intro hh0
  intro hh1
  exfalso
  try clear v0
  linarith
