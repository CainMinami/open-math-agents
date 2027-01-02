import OMAStatements.S_mo_294524_c2

theorem OMA.solution : type_of% @OMA.S_mo_294524_c2.main := by
  intro N hN χ
  refine ⟨fun p => χ.norm_le_one p, χ.LFunction, ?_, χ.differentiableAt_LFunction⟩
  intro s hs
  rw [χ.LFunction_eq_LSeries hs]
  exact χ.LSeries_eulerProduct_hasProd hs
