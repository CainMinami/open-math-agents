import OMAStatements.S_mo_387065_c2

open OMA.S_mo_387065_c2

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_387065_c2.main := by
  intro rule
  cases rule
  · refine ⟨⟨![![10,6,9], ![14,16,2], ![13,17,4]], ![15,9,4], ![10,1,13]⟩,
      (2,1), (1,0), (0,2), (1,1), (2,0), (0,2), 2,0,1, ?_⟩
    decide +kernel
  · refine ⟨⟨![![15,1,18], ![8,4,10], ![12,3,16]], ![2,5,12], ![10,15,3]⟩,
      (2,2), (0,0), (1,1), (0,2), (2,0), (1,1), 0,1,2, ?_⟩
    decide +kernel
