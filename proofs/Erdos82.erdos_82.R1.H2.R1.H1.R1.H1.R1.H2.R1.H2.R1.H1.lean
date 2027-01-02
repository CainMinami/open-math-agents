import OMAReductions.R_Erdos82_erdos_82_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_Erdos82_erdos_82_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro M he ho
  exact (ho he).elim
