import OMAReductions.R_oeis_a037197_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a037197_R1_H2_R1_H2_R1.H1 := by
  intro n _ hn hbig
  have hcontra : ¬ 10 ^ 6 < 600 := by decide
  exact absurd (lt_of_lt_of_le hbig hn) hcontra
