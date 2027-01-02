import OMAStatements.S_oeis_a171111_c2

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 20000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a171111_c2.main := by
  decide +kernel
