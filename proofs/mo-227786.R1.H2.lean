import OMAReductions.R_mo_227786_R1
import Mathlib

namespace OMA.P_mo_227786_R1_H2

theorem main : OMA.R_mo_227786_R1.H2 := by
  intro K hK
  exact hK.isBounded.subset_ball (0 : OMA.S_mo_227786.E 4)

end OMA.P_mo_227786_R1_H2
