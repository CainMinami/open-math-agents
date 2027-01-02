import OMAStatements.S_oeis_a131178_c2

open PowerSeries OMA.S_oeis_a131178_c2

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a131178_c2.main) := by
  intro h
  obtain ⟨N, hN⟩ := h 1
  have e := hN N le_rfl
  change coeff 1 _ = ((1 : ℕ) : ℚ) at e
  have low (p : PowerSeries ℚ) : coeff 1 (X^2 * p) = 0 := by
    rw [coeff_X_pow_mul', if_neg (by decide)]
  have shift (p : PowerSeries ℚ) : coeff 1 (X * p) = constantCoeff p := by
    simpa [coeff_zero_eq_constantCoeff] using coeff_X_pow_mul p 1 0
  have inv := PowerSeries.mul_inv_cancel (D 0) (by simp [D])
  have lin := congrArg (coeff 1) inv
  simp [D, sub_mul, add_mul, two_mul, shift, constantCoeff_inv, coeff_one] at lin
  rw [T, sub_mul, one_mul] at e
  simp [B, D, mul_assoc, low, two_mul, coeff_one] at e
  linarith
