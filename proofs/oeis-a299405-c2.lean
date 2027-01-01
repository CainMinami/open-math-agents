import OMAStatements.S_oeis_a299405_c2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a299405_c2.main) := by
  intro h
  have hc : (OMA.S_oeis_a299405_c2.round 26).c = 113 := by decide +kernel
  have hu := (h 26).2.2.1.2
  rw [hc] at hu
  norm_num at hu
