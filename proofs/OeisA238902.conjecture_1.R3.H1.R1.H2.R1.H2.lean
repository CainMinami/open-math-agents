import OMAReductions.R_OeisA238902_conjecture_1_R3_H1_R1_H2_R1

-- Step OeisA238902.conjecture_1.R3.H1.R1.H2.R1.H2: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_OeisA238902_conjecture_1_R3_H1_R1_H2_R1.H2 := by
  intro v0
  intro hh0
  intro hh1
  exfalso
  try clear v0
  omega
