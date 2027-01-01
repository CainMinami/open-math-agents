import OMAStatements.S_oeis_a308843_c2

open OMA.S_oeis_a308843_c2


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem at195 : a 195 = 1703121 := by decide +kernel
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
private theorem at196 : a 196 = 1701579 := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a308843_c2.main) := by
  intro h
  have bad : a 195 < a 196 := h 48 (by decide)
  rw [at195, at196] at bad
  exact (by decide : ¬ (1703121 : ℕ) < 1701579) bad
