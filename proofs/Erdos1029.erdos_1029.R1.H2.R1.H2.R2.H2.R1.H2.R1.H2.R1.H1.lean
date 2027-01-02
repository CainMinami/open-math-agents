import OMAReductions.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1

-- Credit: @charlesbreeze with GPT-6 for the contradiction proof.
-- Credit: @adavidzh for the parent reduction.

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R1_H2_R1_H2_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro a he ho
  exact (ho he).elim
