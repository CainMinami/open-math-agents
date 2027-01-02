import OMAReductions.R_oeis_a237819_R1_H2_R2_H3_R1_H2_R1_H2_R1

-- Step oeis-a237819.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a237819_R1_H2_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro x0 h0 h1 h2
  exfalso
  try clear h0
  norm_num at h2
  omega
