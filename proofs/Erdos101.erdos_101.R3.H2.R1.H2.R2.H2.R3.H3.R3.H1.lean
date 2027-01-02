import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R3_H3_R3
import Mathlib

-- Step Erdos101.erdos_101.R1.H1.R1.H1.R3.H2.R2.H3.R3.H1
-- Credit: @dogaozden

-- Source: pencil_bound in reduction Erdos101.erdos_101.R3.H2.R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H2_R3_H3_R3.H1 := by
  intro S _ A hA p hp
  have := OMA.R_Erdos101_erdos_101_R3_H2_R1.pencil_bound hA hp
  have := Finset.card_pos.mpr ⟨p, hp⟩
  omega
