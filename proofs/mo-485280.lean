import OMAStatements.S_mo_485280

-- Problem: mo-485280
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_485280.main := by
  intro E V _ _ _ _ _ _ _ _
  have tower := Module.finrank_mul_finrank ℚ E V
  have hd : 0 < Module.finrank ℚ E := Module.finrank_pos
  refine ⟨tower, ?_, ?_⟩
  · rw [← tower, mul_eq_left₀ hd.ne']
  · intro h
    rw [← tower, h]
    exact ⟨mul_comm _ _, Module.finrank ℚ E, mul_two _⟩
