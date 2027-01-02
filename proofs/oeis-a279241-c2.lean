import OMAStatements.S_oeis_a279241_c2

open OMA.S_oeis_a279241_c2

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a279241_c2.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro n m rfl
    unfold f
    ring
  · intro n hlo hhi
    interval_cases n <;> norm_num [f]
  · norm_num [f]
  · norm_num [f]
