import OMAReductions.R_oeis_a213653_R1_H1_R1_H2_R1_H1_R1_H2_R1

-- Step oeis-a213653.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_oeis_a213653_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro x0 x1 h0 h1
  exfalso
  omega
