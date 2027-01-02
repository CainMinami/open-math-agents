import OMAReductions.R_OeisA2426_conjecture_R1_H2_R1_H1_R1_H2_R1

-- Step OeisA2426.conjecture.R1.H2.R1.H1.R1.H2.R1.H1
-- The only prime forced by the hypothesis is 5, and a(5) = 51 is not 1 mod 625.

open OeisA2426

theorem OMA.solution : OMA.R_OeisA2426_conjecture_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro p hp h5 hp5
  subst hp5
  decide
