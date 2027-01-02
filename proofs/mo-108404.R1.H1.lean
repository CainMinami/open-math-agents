import OMAReductions.R_mo_108404_R1
import Mathlib

-- Credit: @LordMike

theorem OMA.solution : OMA.R_mo_108404_R1.H1 := by
  intro k _ _ _ H _ _ _ _ V _ _ _ _ hc hV
  have : IsMulCommutative H := ⟨⟨hc⟩⟩
  have : Module.Finite k V := Module.Finite.trans H V
  rw [IsSimpleModule.finrank_eq_one_of_isMulCommutative H V k]
  exact one_dvd _
