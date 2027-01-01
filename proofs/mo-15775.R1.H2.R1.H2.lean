import OMAReductions.R_mo_15775_R1_H2_R1

-- Credit: @king-p3nguin, with Codex assistance.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/71c5dfefda9d02ea3f893bfb4fab4a6e89c00b6e/reductions/mo-15775.R1.H2.R1.lean#L42-L75
-- Credit: @adavidzh for the case split on Nonempty B.
-- The negative branch cannot occur, even if the algebra has only one element.
theorem OMA.solution : OMA.R_mo_15775_R1_H2_R1.H2 := by
  intro B _ _ h
  exact (h ⟨(0 : B)⟩).elim
