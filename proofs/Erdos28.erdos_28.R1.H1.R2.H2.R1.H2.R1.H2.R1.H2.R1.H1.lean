import OMAReductions.R_Erdos28_erdos_28_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @adavidzh
theorem OMA.solution : OMA.R_Erdos28_erdos_28_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro G even odd
  exact (odd even).elim
