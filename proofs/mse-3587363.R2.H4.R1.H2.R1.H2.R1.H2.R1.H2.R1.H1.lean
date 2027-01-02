import OMAReductions.R_mse_3587363_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step mse-3587363.R2.H4.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_mse_3587363_R2_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x0 x1 x2 x3 h0 h1 h2
  exfalso
  try clear h0
  omega
