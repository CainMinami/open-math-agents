import OMAStatements.S_mo_344406_c2

theorem OMA.solution : type_of% @OMA.S_mo_344406_c2.main := by
  intro R _ _ _ G _ _
  unfold OMA.S_mo_344406_c2.lieModule
  infer_instance
