import OMAReductions.R_Erdos141_erdos_141_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos141.erdos_141.R1.H2.R1.H1.R2.H2.R1.H2.R1.H2.R1.H2.R1.H1: contradictory hypotheses (mod_conflict)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos141_erdos_141_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro v0 v1 v2 v3
  intro hh0
  intro hh1
  exfalso
  try clear v0
  try clear v1
  try clear v2
  try clear v3
  omega
