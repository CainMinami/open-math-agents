import OMAReductions.R_Erdos1158_erdos_1158_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos1158_erdos_1158_R3_H2_R1.H1 := by
  intro t r h0 h1
  exact False.elim (h1 h0)
