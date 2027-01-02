import OMAReductions.R_Erdos162_erdos_162_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos162_erdos_162_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro v0 h0 h1
  exact False.elim (h1 h0)
