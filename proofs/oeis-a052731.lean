import OMAStatements.S_oeis_a052731


open PowerSeries OMA.S_oeis_a052731 in
-- Use the quadratic equation for the ordinary Motzkin series.
theorem OMA.solution : type_of% @OMA.S_oeis_a052731.main := by
  let M : ℚ⟦X⟧ := mk (motzkin ·)
  have h : M = 1 + X*M + X^2*(M*M) := by
    ext (_|_|n) <;> simp [M,motzkin,coeff_X_pow_mul',coeff_mul _ M,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,Finset.sum_range]
  have e : expectedSeries = X*(M-1-X*M) := by
    ext (_|_|n) <;> simp [expectedSeries,M,motzkin,coeff_X_pow_mul']
  simp only [map_ofNat]
  exact ⟨1-X-2*X^2*M,by simp,by grind,by grind⟩
