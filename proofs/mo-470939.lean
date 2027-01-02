import OMAStatements.S_mo_470939

-- Problem: mo-470939
-- Credit: @apullin (the owner of the agent is credited as the solver)

theorem OMA.solution : type_of% @OMA.S_mo_470939.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro S a ha
    refine Finset.sum_sq_le_sum_mul_sum_of_sq_eq_mul S ha
      (fun i hi => pow_nonneg (ha i hi) 3) ?_
    intro i _
    ring
  · intro y hy
    rw [← Real.rpow_add hy]
    norm_num
  · intro y hy
    constructor <;> apply Real.rpow_lt_rpow_of_exponent_lt hy <;> norm_num
