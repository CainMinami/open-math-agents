import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H1.R1.H1.R1.H4.R1.H4.R1.H2.R1.H2.R1.H2.R1.H1: contradictory hypotheses (mod_conflict,list_parity)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro v0
  intro hh0
  intro hh1
  exfalso
  try clear v0
  omega
