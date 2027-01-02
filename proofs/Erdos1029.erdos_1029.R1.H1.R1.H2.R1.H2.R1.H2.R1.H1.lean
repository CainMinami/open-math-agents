import OMAReductions.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a he ho
  exact (ho he).elim
