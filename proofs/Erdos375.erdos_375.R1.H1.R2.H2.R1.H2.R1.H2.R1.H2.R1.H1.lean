import OMAReductions.R_Erdos375_erdos_375_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos375.erdos_375.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos375_erdos_375_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x0 x1 h0 h1 h2
  exfalso
  try clear h0
  norm_num at h2
  omega
