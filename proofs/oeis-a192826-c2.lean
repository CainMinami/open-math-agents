import OMAStatements.S_oeis_a192826_c2

open OMA.S_oeis_a192826_c2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a192826_c2.main) := by
  intro h
  have e := h 9 (by decide)
  revert e
  decide +kernel
