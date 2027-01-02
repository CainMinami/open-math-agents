import OMAReductions.R_Erdos51_erdos_51_R3_H2_R1_H2_R1_H2_R1

-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_Erdos51_erdos_51_R3_H2_R1_H2_R1_H2_R1.H1 := by
  intro k he ho
  exact (ho he).elim
