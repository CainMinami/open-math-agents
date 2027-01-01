import OMAReductions.R_mo_506403_R1
import Mathlib

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_506403_R1.H2 := by
  intro M _ hM _ hx
  obtain ⟨x, _⟩ := hx
  exact absurd ⟨x⟩ hM
