import OMAReductions.R_oeis_a352627_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a352627.R1.H1.R1.H2.R1.H2.R1.H1: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a352627_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro v0
  intro hh0
  intro hh1
  intro hh2
  exfalso
  try clear hh1
  try clear v0
  omega
