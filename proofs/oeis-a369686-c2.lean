import OMAStatements.S_oeis_a369686_c2

open OMA.S_oeis_a369686_c2

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a369686_c2.main := by
  have h : a359804 31 = 26 := by decide +kernel
  have t : a369686 31 = 13 := by decide +kernel
  refine ⟨h, by decide +kernel, t, ?_⟩
  intro hs
  have e := hs 31 (by decide)
  rw [h, t, a014963] at e
  split at e <;> revert e <;> decide
