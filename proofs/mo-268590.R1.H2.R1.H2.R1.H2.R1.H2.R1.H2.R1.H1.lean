import OMAReductions.R_mo_268590_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step mo-268590.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1
-- For 1200 < N <= 2400 and b >= 2, length >= 9 in base b forces b = 2 (since 3^8 = 6561 > 2400),
-- and then base b + 2 = 4 has 4^5 = 1024 < N <= 2400 < 4096 = 4^6, giving even digit length 6.

theorem OMA.solution : OMA.R_mo_268590_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N b hlo hhi hb hlen hodd _ _ _
  have hN0 : N ≠ 0 := by omega
  have hlen_eq : (Nat.digits b N).length = Nat.log b N + 1 := Nat.digits_len b N hb hN0
  have hlog8 : 8 ≤ Nat.log b N := by omega
  have hpow : b ^ 8 ≤ N :=
    le_trans (Nat.pow_le_pow_right (by omega) hlog8) (Nat.pow_log_le_self b hN0)
  have hb2 : b = 2 := by
    by_contra hne
    have hb3 : 3 ≤ b := by omega
    have h38 : 3 ^ 8 ≤ b ^ 8 := Nat.pow_le_pow_left hb3 8
    omega
  subst hb2
  have hodd4 : Odd (Nat.digits 4 N).length := hodd 2 (by omega)
  have hlen4 : (Nat.digits 4 N).length = Nat.log 4 N + 1 := Nat.digits_len 4 N (by omega) hN0
  have hlog4_ge : 5 ≤ Nat.log 4 N := Nat.le_log_of_pow_le (by omega) (by omega)
  have hlog4_lt : Nat.log 4 N < 6 := Nat.log_lt_of_lt_pow hN0 (by omega)
  have hlen6 : (Nat.digits 4 N).length = 6 := by omega
  rw [hlen6] at hodd4
  exact absurd hodd4 (by decide)
