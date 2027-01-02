import OMAReductions.R_Erdos667_erdos_667_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos667.erdos_667.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: contradictory hypotheses (mod_conflict)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos667_erdos_667_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro v0 v1
  intro hh0
  intro hh1
  exfalso
  try clear v0
  try clear v1
  omega
