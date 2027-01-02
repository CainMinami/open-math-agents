import OMAReductions.R_OeisA237348_conjecture_2_R2_H1_R1
import Mathlib

open Finset

theorem OMA.solution : OMA.R_OeisA237348_conjecture_2_R2_H1_R1.H3 := by
  intro d
  refine ⟨![3,3,5,3,3,5,3,3,5,3] d, ?_⟩
  fin_cases d <;> decide
