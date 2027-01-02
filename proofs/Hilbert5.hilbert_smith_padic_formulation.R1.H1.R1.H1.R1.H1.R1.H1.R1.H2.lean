import OMAReductions.R_Hilbert5_hilbert_smith_padic_formulation_R1_H1_R1_H1_R1_H1_R1_H1_R1

theorem OMA.solution : OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  unfold OMA.R_Hilbert5_hilbert_smith_padic_formulation_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2
  intro n h1 h2 h3 Y t1 t2 t3 t4 t5 p f1 f2 f3 f4
  exfalso
  cases h3 with
  | inl h => rw [h] at h1; linarith
  | inr h => rw [h] at h1; linarith
