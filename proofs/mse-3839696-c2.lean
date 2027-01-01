import OMAStatements.S_mse_3839696_c2

open OMA.S_mse_3839696_c2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in

private theorem quartic_value : f 945 945 = -12645234000 := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_mse_3839696_c2.main) := by
  intro h
  have hp := h 945 ⟨472, rfl⟩ (by decide)
  change 0 < f 945 945 at hp
  rw [quartic_value] at hp
  norm_num at hp
