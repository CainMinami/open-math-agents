import OMAStatements.S_oeis_a136304


open PowerSeries OMA.S_oeis_a136304 in
-- Eliminate the square root before extracting coefficients.
theorem OMA.solution : type_of% @OMA.S_oeis_a136304.main := by
  intro S G s _ g n hn
  obtain ⟨m,rfl⟩ := le_iff_exists_add'.mp hn
  have h : 2*S^2*(1-X)*d⁄dX ℚ ((1-X)^2*S) =
      ((1-X)*d⁄dX ℚ (S^2)-4*S^2)*((1-X)^2*S) := by simp; ring
  rw [s,show (1-X)^2*S=(1-X)^2-2*X*(1-3*X+2*X^2-X^3)*G from by linear_combination g] at h
  simp [← map_ofNat C, Derivation.leibniz] at h
  simp only [map_ofNat] at h
  ring_nf at h
  apply_fun coeff (m+5) at h
  rcases m with _|m <;> simp [← map_ofNat C,coeff_X_pow_mul',coeff_derivative,-coeff_zero_eq_constantCoeff,coeff_X] at h ⊢ <;> grind
