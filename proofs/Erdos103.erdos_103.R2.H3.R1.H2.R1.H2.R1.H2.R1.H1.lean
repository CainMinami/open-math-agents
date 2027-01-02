import OMAReductions.R_Erdos103_erdos_103_R2_H3_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos103.erdos_103.R2.H3.R1.H2.R1.H2.R1.H2.R1.H1: contradictory hypotheses (mod_conflict)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos103_erdos_103_R2_H3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro v0
  intro hh0
  intro hh1
  exfalso
  try clear v0
  omega
