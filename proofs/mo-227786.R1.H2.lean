import OMAReductions.R_mo_227786_R1
import Mathlib

theorem OMA.solution : OMA.R_mo_227786_R1.H2 := by
  intro K hK
  exact hK.isBounded.subset_ball (0 : OMA.S_mo_227786.E 4)
