import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1

-- Credit: @jmillertasirio
theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro n he hn _ _
  refine ⟨1, ?_⟩
  rw [Function.iterate_one, CollatzConjecture.collatzStep, if_pos (Nat.even_iff.mpr he)]
  omega
