import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R22

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R22.H1 := by
  intro m n k hk hsmall hsum
  have hm : m < 5 := (Nat.mul_lt_mul_left (by decide : 0 < 2)).mp (show 2 * m < 2 * 5 by simpa using hsmall)
  exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left k n) hsum) hm) (Nat.not_lt.mpr hk)
