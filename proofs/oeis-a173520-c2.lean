import OMAStatements.S_oeis_a173520_c2

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem OMA.solution : type_of% @OMA.S_oeis_a173520_c2.main := by
  decide +kernel
