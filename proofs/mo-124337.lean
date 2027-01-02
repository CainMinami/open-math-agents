import OMAStatements.S_mo_124337

theorem OMA.solution : type_of% @OMA.S_mo_124337.main := by
  unfold OMA.S_mo_124337.good
  refine ⟨?_, ⟨{(1,0),(0,1)}, ?_, by decide⟩⟩
  · decide +revert
  · decide
