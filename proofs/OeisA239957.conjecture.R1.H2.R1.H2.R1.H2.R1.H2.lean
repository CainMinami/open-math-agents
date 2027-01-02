import OMAReductions.R_OeisA239957_conjecture_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! Count the same finite incidence relation by its two projections. -/

open Finset

theorem OMA.solution : OMA.R_OeisA239957_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro Q X P _
  simp only [← sum_boole]
  exact sum_comm
