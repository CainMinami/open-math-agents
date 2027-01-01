import OMAReductions.R_oeis_a067126_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a067126.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a067126_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro x0 x1 h0 h1 h2
  exfalso
  try clear h0
  norm_num at h2
  omega
