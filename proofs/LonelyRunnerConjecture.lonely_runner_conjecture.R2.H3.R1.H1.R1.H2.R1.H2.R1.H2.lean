import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H2_R1_H2_R1

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H1.R1.H2.R1.H2.R1.H2

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro k hodd hge hp
  rcases hp.eq_two_or_odd with h | h <;> omega
