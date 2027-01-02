import OMAReductions.R_Erdos11_erdos_11_variants_all_odd_R2_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_all_odd_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro n _ hn _ hbig
  have hcontra : ¬ (2 ^ 50 ≤ 600) := by decide
  exact absurd (le_trans hbig hn) hcontra
