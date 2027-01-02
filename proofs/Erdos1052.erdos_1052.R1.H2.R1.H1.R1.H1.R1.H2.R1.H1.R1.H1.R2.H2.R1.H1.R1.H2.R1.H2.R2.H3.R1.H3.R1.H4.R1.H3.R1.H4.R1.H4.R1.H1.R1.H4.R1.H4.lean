import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1
import Mathlib

/-! Close the indicated original-set states directly at their empty frontiers. -/
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H4_R1_H4_R1_H1_R1_H4_R1.H4 := by
  intro p hp high mod3 far T allowed balance st member inv
  simp at member
  rcases member with rfl | rfl | rfl | rfl
  · exact No37Window367.of_check (st := (2510302144200966144, 1571428867841297741, [1031, 607, 367, 127, 61, 47], 1031, 5)) (frontier := [])
      (by simp) (by decide +kernel) p hp high mod3 far T allowed balance inv
  · exact No37Window367.of_check (st := (2802197742363869184, 1754330384951827061, [1151, 607, 367, 127, 61, 47, 43], 1151, 6)) (frontier := [])
      (by simp) (by decide +kernel) p hp high mod3 far T allowed balance inv
  · exact No37Window367.of_check (st := (2670844723190562816, 1672024702252088867, [1097, 607, 367, 127, 47, 43], 1097, 6)) (frontier := [])
      (by simp) (by decide +kernel) p hp high mod3 far T allowed balance inv
  · exact No37Window367.of_check (st := (1882726608150724608, 1178190606053659703, [773, 607, 367, 127, 61, 47], 773, 6)) (frontier := [])
      (by simp) (by decide +kernel) p hp high mod3 far T allowed balance inv
