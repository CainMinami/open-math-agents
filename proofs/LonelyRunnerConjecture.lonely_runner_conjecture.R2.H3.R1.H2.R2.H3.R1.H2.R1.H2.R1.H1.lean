import OMAReductions.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R2_H3_R1_H2_R1_H2_R1

-- Step LonelyRunnerConjecture.lonely_runner_conjecture.R2.H3.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1: contradictory hypotheses (mod_conflict)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_LonelyRunnerConjecture_lonely_runner_conjecture_R2_H3_R1_H2_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro v0 v1
  intro hh0
  intro hh1
  exfalso
  try clear v0
  try clear v1
  omega
