import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R3_H1_R3
import Mathlib

-- Step ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R3.H1.R3.H2: hypothesis H2 of reduction ComplexityTheory.P_ne_NP.R2.H3.R1.H2.R3.H1.R3
-- Credit: @Zauberio

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R1_H2_R3_H1_R3.H2 := by
  intro n f P st hP
  apply Finset.card_le_card
  intro t ht
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
  rw [ht]
  exact hP
