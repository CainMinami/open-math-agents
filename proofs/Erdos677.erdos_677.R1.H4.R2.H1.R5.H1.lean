import OMAReductions.R_Erdos677_erdos_677_R1_H4_R2_H1_R5

theorem OMA.solution : OMA.R_Erdos677_erdos_677_R1_H4_R2_H1_R5.H1 := by
  intro n m k e hk he _ hpow
  have h4 : 2 ^ (e + 1) ≤ 4 :=
    le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.add_le_add_right he 1)) (by decide : 2 ^ 2 ≤ 4)
  exact absurd (Nat.lt_of_le_of_lt hk (Nat.lt_of_lt_of_le hpow h4)) (by decide)
