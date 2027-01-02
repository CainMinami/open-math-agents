import OMAStatements.S_wp_babai_s_problem

set_option maxRecDepth 8000 in
set_option synthInstance.maxSize 10000 in
theorem OMA.solution : type_of% @OMA.S_wp_babai_s_problem.main := by
  decide
