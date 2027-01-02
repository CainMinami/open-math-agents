import OMAReductions.R_mo_188161_R1_H2_R1_H2_R1_H1_R1_H2_R1

-- Step mo-188161.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_mo_188161_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro x0 h0 h1
  exfalso
  omega
