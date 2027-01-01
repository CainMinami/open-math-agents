import OMAReductions.R_mo_268590_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- MathOverflow 268590, Vepir. In this bounded branch, the first base
-- alone forces at least 6^6, even without using palindromicity.
theorem OMA.solution : OMA.R_mo_268590_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro N b lo hi hb hd
  have hb' : 1 < b := by omega
  have hn : N ≠ 0 := by omega
  rw [Nat.length_digits b N hb' hn] at hd
  have h : 6 ^ 6 ≤ N :=
    (Nat.pow_le_pow_left hb 6).trans ((Nat.le_log_iff_pow_le hb' hn).mp (by omega))
  norm_num at h
  omega
