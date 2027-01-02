import OMAReductions.R_OeisA7918_conjecture2_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step OeisA7918.conjecture2.R1.H2.R1.H2.R1.H1.R1.H2.R1.H1: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_OeisA7918_conjecture2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro v0
  intro hh0
  intro hh1
  intro hh2
  intro hh3
  intro hh4
  intro hh5
  exfalso
  try clear hh0
  try clear hh2
  try clear hh3
  try clear hh4
  try clear v0
  omega
