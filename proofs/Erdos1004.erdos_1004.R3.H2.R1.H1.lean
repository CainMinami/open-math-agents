import OMAReductions.R_Erdos1004_erdos_1004_R3_H2_R1

-- Step Erdos1004.erdos_1004.R3.H2.R1.H1: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos1004_erdos_1004_R3_H2_R1.H1 := by
  intro v0
  intro hh0
  intro hh1
  exfalso
  try clear v0
  linarith
