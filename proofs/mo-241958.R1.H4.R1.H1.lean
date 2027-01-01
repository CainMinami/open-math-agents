import OMAReductions.R_mo_241958_R1_H4_R1
import Mathlib

set_option maxHeartbeats 1000000 in
theorem OMA.solution : OMA.R_mo_241958_R1_H4_R1.H1 := by
  intros
  first
  | omega
  | decide
  | simp_all
  | tauto
  | norm_num
  | aesop
  | (exfalso; omega)
  | (exfalso; simp_all)
