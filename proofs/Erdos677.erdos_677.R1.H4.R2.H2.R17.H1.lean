-- Credit: @charlesbreeze with GPT-6
-- Credit: @adavidzh for the parent reduction
import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2_H2_R17

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R2_H2_R17.H1 := by
  intro n m k e hk hm hnm
  exact False.elim (by omega)
