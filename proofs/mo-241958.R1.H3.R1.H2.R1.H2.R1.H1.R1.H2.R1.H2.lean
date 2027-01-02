import OMAReductions.R_mo_241958_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step mo-241958.R1.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_mo_241958_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro v0
  intro hh0
  intro hh1
  exfalso
  try clear v0
  omega
