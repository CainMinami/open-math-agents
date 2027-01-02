import OMAReductions.R_oeis_a230668_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a230668_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro m hlo hhi hmod hs _
  have hm : m = 50303 ∨ m = 50483 := by omega
  rcases hm with rfl|rfl
  · exact absurd (hs 0 (by decide) (11,10) (by decide) (by decide)) (by decide)
  · exact absurd (hs 0 (by decide) (19,18) (by decide) (by decide)) (by decide)

