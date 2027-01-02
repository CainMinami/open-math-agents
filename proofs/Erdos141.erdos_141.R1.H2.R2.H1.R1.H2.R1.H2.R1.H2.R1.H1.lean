import OMAReductions.R_Erdos141_erdos_141_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos141_erdos_141_R1_H2_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k M b h hn
  exact absurd h hn
