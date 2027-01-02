import OMAReductions.R_Erdos19_erdos_19_R1_H1_R3_H2_R1_H2_R1

-- Credit: @adavidzh
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R3_H2_R1_H2_R1.H1 := by
  intro n K even odd
  exact (odd even).elim
