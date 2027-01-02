import OMAStatements.S_mo_277517_c2

open OMA.S_mo_277517_c2

set_option maxRecDepth 4096 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_277517_c2.main) := by
  intro h
  have value : mobiusCorrection 2 = -3 / 2 := by decide +kernel
  have bad := h 2 (by decide)
  rw [value] at bad
  exact (by decide +kernel : ((-3 / 2 : ℚ).den ≠ 1)) bad
