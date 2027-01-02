import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Credit: @charlesbreeze with GPT-6 for the contradiction proof.
-- Credit: @adavidzh for the parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/431746

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n he ho
  exact (ho he).elim
