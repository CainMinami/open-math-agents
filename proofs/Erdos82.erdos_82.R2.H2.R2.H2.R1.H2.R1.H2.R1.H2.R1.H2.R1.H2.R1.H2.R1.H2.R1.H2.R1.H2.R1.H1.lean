import OMAReductions.R_Erdos82_erdos_82_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @adavidzh
theorem OMA.solution : OMA.R_Erdos82_erdos_82_R2_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro K even odd
  exact (odd even).elim
