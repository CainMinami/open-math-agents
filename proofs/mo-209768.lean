import OMAStatements.S_mo_209768

-- Problem: mo-209768
-- Statement: statements/mo-209768.lean (declaration OMA.S_mo_209768.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_209768.main := by
  intro a b
  have hd : deriv (fun t : ℝ => a * t + b) = fun _ => a := by
    funext x
    simpa using ((hasDerivAt_id x).const_mul a |>.add_const b).deriv
  have hpos : 0 < Real.sqrt (1 + a^2) := Real.sqrt_pos.2 (by positivity)
  refine ⟨fun x => ?_, fun s => ?_⟩
  · simp [hd]
  · simp only [hd]
    refine ⟨s / Real.sqrt (1 + a^2), ?_, ?_⟩
    · simp; field_simp
    · intro y hy
      simp at hy
      field_simp
      linarith
