import OMAStatements.S_mo_285531

-- Problem: mo-285531
-- Statement: statements/mo-285531.lean (declaration OMA.S_mo_285531.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_285531.main := by
  intro u
  have h : ∀ s : ℝ, deriv (deriv (u s)) 0 = 2 * s := by
    intro s
    have h1 : deriv (u s) = fun x => 2 * s * x := by
      funext x
      simp [u]
      ring
    rw [h1]
    simp
  simp only [h]
  simp
  rw [intervalIntegral.integral_const_mul, integral_id]
  norm_num
