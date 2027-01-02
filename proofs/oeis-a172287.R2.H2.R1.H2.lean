import OMAReductions.R_oeis_a172287_R2_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a172287_R2_H2_R1.H2 := by
  intro X y n m d hy hy' hm hm' hmn hd hd' hmin sieve
  have hl := Nat.minFac_le_of_dvd (Nat.minFac_prime hm.ne').two_le
    (dvd_trans (Nat.minFac_dvd m) hmn)
  have pow : y^4 < d^9 := by
    calc
      y^4 = (y^2)^2 := by ring
      _ < (n.minFac^9)^2 := Nat.pow_lt_pow_left sieve (by decide)
      _ = (n.minFac^2)^9 := by ring
      _ ≤ d^9 := Nat.pow_le_pow_left ((Nat.pow_le_pow_left hl 2).trans hmin) 9
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have he := Nat.mul_div_cancel' hd
  have hq : 0 < m/d := Nat.div_pos (Nat.le_of_dvd (by omega) hd) hdpos
  have cub : m ≤ (m/d)^3 := by
    apply le_of_mul_le_mul_left _ (show 0 < m^2 by positivity)
    calc
      m^2*m = m^3 := by ring
      _ = d^3*(m/d)^3 := by rw [← mul_pow, he]
      _ ≤ m^2*(m/d)^3 := Nat.mul_le_mul_right _ hd'
  have upper : (m/d)^9 < y^5 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (y^4))
    calc
      y^4*(m/d)^9 < d^9*(m/d)^9 := Nat.mul_lt_mul_of_pos_right pow (by positivity)
      _ = m^9 := by rw [← mul_pow, he]
      _ ≤ y^9 := Nat.pow_le_pow_left hm' _
      _ = y^4*y^5 := by ring
  exact ⟨lt_of_le_of_lt (Nat.pow_le_pow_left hy _) pow,cub,
    upper.trans_le (Nat.pow_le_pow_left hy' _)⟩
