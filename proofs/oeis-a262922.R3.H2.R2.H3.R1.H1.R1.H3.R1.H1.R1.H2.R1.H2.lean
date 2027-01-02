import OMAReductions.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1

-- Step oeis-a262922.R3.H2.R2.H3.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a262922_R3_H2_R2_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro x0 x1 x2 x3 x4 h0 h1
  exfalso
  omega
