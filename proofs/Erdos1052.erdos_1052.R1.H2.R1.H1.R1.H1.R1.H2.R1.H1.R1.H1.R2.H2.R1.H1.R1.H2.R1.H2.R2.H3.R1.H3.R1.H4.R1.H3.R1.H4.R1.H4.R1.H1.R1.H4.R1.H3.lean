import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

/-! Close the indicated original-set states directly at their empty frontiers. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1.H3 := by
  intro p hp high mod3 far T allowed balance st member inv
  obtain rfl := List.mem_singleton.mp member
  exact No37Window367.of_check (st := (1853537048334434304, 1159900454342606771, [761, 607, 367, 61, 47, 43], 761, 5)) (frontier := [])
      (by simp) (by decide +kernel) p hp high mod3 far T allowed balance inv
