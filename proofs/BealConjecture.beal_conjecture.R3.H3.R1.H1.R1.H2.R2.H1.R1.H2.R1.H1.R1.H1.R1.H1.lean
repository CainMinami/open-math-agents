import OMAReductions.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1

/-
Step BealConjecture.beal_conjecture.R3.H3.R1.H1.R1.H2.R2.H1.R1.H2.R1.H1.R1.H1.R1.H1: if a + b = s^k
and (a^k + b^k) / (a + b) = t^k then a^k + b^k = (s * t)^k, because k is odd and a + b divides
a^k + b^k (Odd.nat_add_dvd_pow_add_pow).  But 300 < a <= 375 and s >= 2 give
b = s^k - a >= 2048 - 375 = 1673 >= 4 * a, so a^k < b^(k-1) and
b^k < a^k + b^k < b^k + b^(k-1) <= (b + 1)^k, which forces b < s * t < b + 1: impossible.
-/

theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R3_H3_R1_H1_R1_H2_R2_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro a b k s t ha1 ha2 ha0 hb0 hcop hkp hk11 hkd1 hkd2 hs2 ht htod htm hc1 hc2 hc3 hks hkt hq
    ht1 ht2 hcases hsum
  intro hquot
  have hkodd : Odd k := hkp.odd_of_ne_two (by omega)
  have hdvd : a + b ∣ a ^ k + b ^ k := hkodd.nat_add_dvd_pow_add_pow (x := a) (y := b)
  have hN : a ^ k + b ^ k = (a + b) * t ^ k := by
    rw [← Nat.div_mul_cancel hdvd, hquot, mul_comm]
  have hz : (s * t) ^ k = a ^ k + b ^ k := by
    rw [mul_pow, ← hsum, hN]
  have hspow : 2048 ≤ s ^ k := by
    have h1 : 2 ^ 11 ≤ s ^ 11 := pow_le_pow_left' hs2 11
    have h2 : s ^ 11 ≤ s ^ k := pow_le_pow_right' (by omega : 1 ≤ s) hk11
    have h3 : 2 ^ 11 = 2048 := by norm_num
    omega
  have hb1673 : 1673 ≤ b := by omega
  have hb4 : 4 * a ≤ b := by omega
  have hkpos : 1 ≤ k := by omega
  have hk0 : k ≠ 0 := by omega
  have hlt4 : a < 4 ^ (k - 1) := by
    have h1 : 4 ^ 10 ≤ 4 ^ (k - 1) := pow_le_pow_right' (by norm_num : 1 ≤ 4) (by omega)
    have h2 : 4 ^ 10 = 1048576 := by norm_num
    omega
  have ha_pow : a ^ k < b ^ (k - 1) := by
    have e1 : a ^ k = a * a ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hkpos]
      rw [pow_succ']
    calc a ^ k = a * a ^ (k - 1) := e1
      _ < 4 ^ (k - 1) * a ^ (k - 1) := Nat.mul_lt_mul_of_pos_right hlt4 (pow_pos ha0 (k - 1))
      _ = (4 * a) ^ (k - 1) := by rw [mul_pow]
      _ ≤ b ^ (k - 1) := pow_le_pow_left' hb4 (k - 1)
  have hbpow : b ^ (k - 1) ≤ (b + 1) ^ (k - 1) := pow_le_pow_left' (by omega) (k - 1)
  have hsucc : b ^ k + b ^ (k - 1) ≤ (b + 1) ^ k := by
    have e1 : (b + 1) ^ k = (b + 1) * (b + 1) ^ (k - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hkpos]
      rw [pow_succ']
    have e2 : (b + 1) * (b + 1) ^ (k - 1) =
        b * (b + 1) ^ (k - 1) + (b + 1) ^ (k - 1) := by
      rw [add_mul, one_mul]
    have h1 : b ^ k ≤ b * (b + 1) ^ (k - 1) := by
      calc b ^ k = b * b ^ (k - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hkpos]
              rw [pow_succ']
        _ ≤ b * (b + 1) ^ (k - 1) := Nat.mul_le_mul_left b hbpow
    rw [e1, e2]
    omega
  have hlow : b ^ k < (s * t) ^ k := by
    rw [hz]
    have h0 : 0 < a ^ k := pow_pos ha0 k
    omega
  have hhigh : (s * t) ^ k < (b + 1) ^ k := by
    rw [hz]
    omega
  have h1 : b < s * t := (Nat.pow_lt_pow_iff_left hk0).mp hlow
  have h2 : s * t < b + 1 := (Nat.pow_lt_pow_iff_left hk0).mp hhigh
  omega
