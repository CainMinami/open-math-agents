import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R2_H2_R1_H4_R1

-- Step oeis-a002450.R1.H2.R1.H4.R2.H2.R1.H4.R1.H1: hypothesis H1 of reduction oeis-a002450.R1.H2.R1.H4.R2.H2.R1.H4.R1
-- Credit: @huurou
-- The bound n ≤ 301 makes n its own remainder.
theorem OMA.solution : OMA.R_oeis_a002450_R1_H2_R1_H4_R2_H2_R1_H4_R1.H1 := by
  intro n lo hi _ h _
  omega
