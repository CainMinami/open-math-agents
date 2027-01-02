import OMAReductions.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R2_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R2_H1_R1.H1 := by
  unfold OMA.R_Oppermann_oppermann_conjecture_parts_i_R1_H2_R2_H1_R1.H1
  intro x _ _ hx
  subst hx
  refine ⟨1001003, ?_, ?_⟩
  · simp [Finset.mem_Ioo]
  · norm_num
