import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction reductions/Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H3.R1.H1.R1.H2.R1.H2.R1
-- Credit: @xterLeVrai
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n he hn _ _
  refine ⟨1, ?_⟩
  rw [Function.iterate_one, CollatzConjecture.collatzStep, if_pos (Nat.even_iff.mpr he)]
  omega
