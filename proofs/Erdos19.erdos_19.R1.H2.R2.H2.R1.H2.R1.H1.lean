import OMAReductions.R_Erdos19_erdos_19_R1_H2_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro n L h0 hn
  exact absurd h0 hn
