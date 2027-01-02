import OMAReductions.R_Erdos1184_erdos_1184_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_Erdos1184_erdos_1184_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1184_erdos_1184_R1_H2_R1_H2_R1.H1
  intro ρ _ M b _ hM
  subst hM
  apply Filter.Eventually.of_forall
  intro k n hnk hnk2
  simp only [pow_one] at hnk2
  omega
