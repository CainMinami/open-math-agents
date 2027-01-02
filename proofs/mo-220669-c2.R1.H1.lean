import OMAReductions.R_mo_220669_c2_R1

-- Step mo-220669-c2.R1.H1: contradictory hypotheses (linear_bounds)
-- Credit: @xterLeVrai

theorem OMA.solution : OMA.R_mo_220669_c2_R1.H1 := by
  intro v0
  intro hh0
  intro hh1
  exfalso
  try clear v0
  linarith
