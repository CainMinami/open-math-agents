import OMAReductions.R_oeis_a234347_R1_H2_R1_H2_R1

-- Step oeis-a234347.R1.H2.R1.H2.R1.H1: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a234347_R1_H2_R1_H2_R1.H1 := by
  intro x0 h0 h1 h2
  exfalso
  try clear h0
  omega
