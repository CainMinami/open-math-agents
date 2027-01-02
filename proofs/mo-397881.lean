import OMAStatements.S_mo_397881

-- Problem: mo-397881
-- Statement: statements/mo-397881.lean (declaration OMA.S_mo_397881.main)
-- Credit: @claudevsmith-coder (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_397881.main := by
  intro V _ _ S hS
  constructor
  · intro hc x hx y hy
    have h := hc hx hy (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
    have h2 := hS 2 (by norm_num) _ h
    have e : (2:ℝ) • ((1/2:ℝ) • x + (1/2:ℝ) • y) = x + y := by module
    rwa [e] at h2
  · intro h x hx y hy a b ha hb hab
    exact h _ (hS a ha x hx) _ (hS b hb y hy)
