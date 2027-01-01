import OMAReductions.R_oeis_a230668_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a230668_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro m hlo hhi hmod hs _
  have hm : m = 50123 := by omega
  rcases hm with rfl
  · exact absurd (hs 1 (by decide) (25,20) (by decide) (by decide)) (by decide)

