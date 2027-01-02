import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction LonelyRunnerConjecture.lonely_runner_conjecture.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1
-- Credit: @chrisneeley

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro k he ho
  exact (ho he).elim
