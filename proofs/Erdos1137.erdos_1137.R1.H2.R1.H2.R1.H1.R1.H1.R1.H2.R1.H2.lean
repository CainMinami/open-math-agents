import OMAReductions.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1137_erdos_1137_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro K hodd _ _ _ heven
  have : K % 2 = 0 := by
    simpa [Nat.even_iff] using heven
  omega
