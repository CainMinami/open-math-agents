import OMAReductions.R_Erdos1029_erdos_1029_R2_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @charlesbreeze with GPT-6 for the contradiction proof.
-- Credit: @adavidzh for the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/435111

theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R2_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro a K he ho
  exact (ho he).elim
