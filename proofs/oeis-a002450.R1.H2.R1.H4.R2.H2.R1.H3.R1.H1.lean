import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R2_H2_R1_H3_R1

-- The bound n ≤ 301 makes n its own remainder.
theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H4_R2_H2_R1_H3_R1.H1 := by
  intro n lo hi _ h _
  omega
