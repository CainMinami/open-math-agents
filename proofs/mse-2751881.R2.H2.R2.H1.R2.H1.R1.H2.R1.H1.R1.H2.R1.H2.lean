import OMAReductions.R_mse_2751881_R2_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1

-- Step mse-2751881.R2.H2.R2.H1.R2.H1.R1.H2.R1.H1.R1.H2.R1.H2: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_mse_2751881_R2_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro v0
  intro hh0
  intro hh1
  exfalso
  try clear v0
  omega
