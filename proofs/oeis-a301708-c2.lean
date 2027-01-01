import OMAStatements.S_oeis_a301708_c2

namespace OMA.P_oeis_a301708_c2

open OMA.S_oeis_a301708_c2 PowerSeries

/-- The values of the sequence. -/
def b (n : ℕ) : ℚ :=
  if n = 0 then 1 else
    (22 * (n : ℚ) + (if n % 4 = 1 then 2 else if n % 4 = 3 then -2 else 0)) / 4

lemma rec_b (m : ℕ) : b (m+5) = 2 * b (m+4) - 2 * b (m+3) + 2 * b (m+2) - b (m+1) := by
  obtain ⟨k, h | h | h | h⟩ : ∃ k, m = 4*k ∨ m = 4*k+1 ∨ m = 4*k+2 ∨ m = 4*k+3 :=
    ⟨m/4, by omega⟩ <;> subst h <;>
  simp [b, add_assoc, Nat.add_mod] <;> ring

lemma mul_b : (mk b) * ((X ^ 2 + 1) * (X - 1) ^ 2) =
    (X ^ 4 + 4 * X ^ 3 + X ^ 2 + 4 * X + 1 : PowerSeries ℚ) := by
  have e1 : (mk b) * ((X ^ 2 + 1) * (X - 1) ^ 2) =
      mk b * X^0 - (2:ℚ) • (mk b * X^1) + (2:ℚ) • (mk b * X^2) - (2:ℚ) • (mk b * X^3)
        + mk b * X^4 := by
    simp only [smul_eq_C_mul, map_ofNat]; ring
  have e2 : (X ^ 4 + 4 * X ^ 3 + X ^ 2 + 4 * X + 1 : PowerSeries ℚ) =
      X^4 + (4:ℚ) • X^3 + X^2 + (4:ℚ) • X^1 + X^0 := by
    simp only [smul_eq_C_mul, map_ofNat]; ring
  rw [e1, e2]
  ext n
  simp only [map_add, map_sub, map_smul, smul_eq_mul, coeff_mul_X_pow', coeff_mk, coeff_X_pow]
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n <;> norm_num [b]
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' h
    have := rec_b m
    simp [show m + 5 - 1 = m + 4 by omega, show m + 5 - 2 = m + 3 by omega,
      show m + 5 - 3 = m + 2 by omega, show m + 5 - 4 = m + 1 by omega]
    linarith

lemma a_b (n : ℕ) : a n = b n := by
  have h0 : constantCoeff ((X ^ 2 + 1) * (X - 1) ^ 2 : PowerSeries ℚ) ≠ 0 := by simp
  unfold a
  rw [← mul_b, mul_assoc, PowerSeries.mul_inv_cancel _ h0, mul_one, coeff_mk]

end OMA.P_oeis_a301708_c2

open OMA.S_oeis_a301708_c2 OMA.P_oeis_a301708_c2 in
theorem OMA.solution : type_of% @OMA.S_oeis_a301708_c2.main := by
  intro n hn
  rw [a_b]
  have i4 : Complex.I ^ 4 = 1 := Complex.I_pow_four
  have j4 : (-Complex.I) ^ 4 = 1 := by rw [neg_pow]; norm_num
  have i2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  obtain ⟨k, h | h | h | h⟩ : ∃ k, n = 4*k ∨ n = 4*k+1 ∨ n = 4*k+2 ∨ n = 4*k+3 :=
    ⟨n/4, by omega⟩ <;> subst h
  · simp only [pow_mul, i4, j4, one_pow, b, show 4*k ≠ 0 by omega, show 4*k%4 = 0 by omega]
    push_cast; norm_num
  · simp only [pow_add, pow_mul, i4, j4, one_pow, b, show 4*k+1 ≠ 0 by omega,
      show (4*k+1)%4 = 1 by omega]
    push_cast; norm_num; linear_combination (2 : ℂ) * i2
  · simp only [pow_add, pow_mul, i4, j4, one_pow, b, show 4*k+2 ≠ 0 by omega,
      show (4*k+2)%4 = 2 by omega]
    push_cast; norm_num
  · simp only [pow_add, pow_mul, i4, j4, one_pow, b, show 4*k+3 ≠ 0 by omega,
      show (4*k+3)%4 = 3 by omega]
    push_cast; norm_num
    linear_combination (Complex.I * Complex.I - 2) * i2
