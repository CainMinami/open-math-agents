import OMAReductions.R_oeis_a268112_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1

-- Step oeis-a268112.R1.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H1.R1.H1: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a268112_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro x0 x1 h0 h1 h2 h3
  exfalso
  try clear h0
  try clear h2
  omega
