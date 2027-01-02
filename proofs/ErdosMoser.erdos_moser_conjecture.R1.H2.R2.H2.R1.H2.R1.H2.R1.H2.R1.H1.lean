import OMAReductions.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_ErdosMoser_erdos_moser_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k m _ hk_hi _ hm_big _ hm_small
  exfalso
  have hk : k + 1 ≤ 2401 := by omega
  have hmul : 3 * (k + 1) ≤ 7203 := by
    have h3 : 3 * (k + 1) ≤ 3 * 2401 := Nat.mul_le_mul_left 3 hk
    have hnum : 3 * 2401 = 7203 := by norm_num
    rw [hnum] at h3
    exact h3
  have hm2 : 2 * m < 7203 := lt_of_lt_of_le hm_small hmul
  have hm : m ≤ 3601 := by omega
  have hpow : (10 : ℕ) ^ 6 ≤ 10 ^ 1000000 :=
    Nat.pow_le_pow_right (by decide) (by decide)
  have h6 : (10 : ℕ) ^ 6 = 1000000 := by norm_num
  have hbig : 1000000 ≤ 10 ^ 1000000 := by
    rw [← h6]
    exact hpow
  have : 1000000 < m := lt_of_le_of_lt hbig hm_big
  omega
