import OMAReductions.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R2_H3_R3
import Mathlib

-- Credit: @dogaozden

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R2_H2_R1_H2_R2_H3_R3.H1 := by
  intro S _ A hA p hp
  have := OMA.R_Erdos101_erdos_101_R1.pencil_bound hA hp
  have := Finset.card_pos.2 ⟨p, hp⟩
  omega
