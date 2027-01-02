import OMAReductions.R_oeis_a176545_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a176545_R1_H1_R1.H1 := by
  intro k _ _ hp hk
  subst hk
  exact absurd hp (by norm_num)
