import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R2.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.H4.R2.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @Cameron-Lyons
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R2_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro B w _ b
  refine ⟨0, ?_⟩
  intro n _ _ S
  intros
  have t : ∀ p ∈ S, 2626 ≤ p := by assumption
  rename_i h
  obtain ⟨p,s,_,l,_⟩ := h
  exact absurd ((t p s).trans (l.trans b)) (by decide)
