import OMAReductions.R_OeisA135508_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step OeisA135508.conjecture.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_OeisA135508_conjecture_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x0 x1 h0 h1 h2 h3
  exfalso
  try clear h0
  try clear h2
  omega
