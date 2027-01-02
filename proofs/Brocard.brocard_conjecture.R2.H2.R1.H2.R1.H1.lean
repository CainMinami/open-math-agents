import OMAReductions.R_Brocard_brocard_conjecture_R2_H2_R1_H2_R1
import Mathlib

theorem OMA.solution :
    OMA.R_Brocard_brocard_conjecture_R2_H2_R1_H2_R1.H1 := by
  intro m hm heq
  subst m
  refine ⟨1601, ?_, by omega, by omega⟩
  norm_num
