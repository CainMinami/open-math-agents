import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

-- Step CollatzConjecture.collatz_conjecture.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction CollatzConjecture.collatz_conjecture.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro u v he ho
  exact (ho he).elim
