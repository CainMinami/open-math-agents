import OMAStatements.S_oeis_a000382_c2

open OMA.S_oeis_a000382_c2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a000382_c2.main) := by
  intro h
  have bad := h 8 le_rfl
  change a 8 = a 7 + a 6 + a 5 - 2 at bad
  have h5 : completions 5 5 0 = 44 := by decide +kernel
  have h6 : completions 6 6 0 = 80 := by decide +kernel
  have h7 : completions 7 7 0 = 144 := by decide +kernel
  have h8 : completions 8 8 0 = 264 := by decide +kernel
  norm_num [a, h5, h6, h7, h8] at bad
