import OMAReductions.R_OeisA7406_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- Step OeisA7406.conjecture.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_OeisA7406_conjecture_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro v0
  intro hh0
  intro hh1
  intro hh2
  intro hh3
  exfalso
  try clear hh0
  try clear hh2
  try clear v0
  omega
