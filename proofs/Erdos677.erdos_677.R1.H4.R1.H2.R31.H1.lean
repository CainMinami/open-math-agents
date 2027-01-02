import OMAReductions.R_Erdos677_erdos_677_R1_H4_R1_H2_R31

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R1_H2_R31.H1 := by
  intro m n k hk hsmall hsum
  have hmul : 3 * 5 ≤ 3 * k := Nat.mul_le_mul_left 3 hk
  have hsumk : m + 15 ≤ m + 3 * k := Nat.add_le_add_left hmul m
  have hlt : m + 15 < 20 := Nat.lt_of_le_of_lt hsumk hsmall
  have hm : m < 5 := (Nat.add_lt_add_iff_right).mp (show m + 15 < 5 + 15 by simpa using hlt)
  exact absurd (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left k n) hsum) hm) (Nat.not_lt.mpr hk)
