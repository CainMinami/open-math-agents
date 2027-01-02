import OMAStatements.S_oeis_a128057


open PowerSeries OMA.S_oeis_a128057 in
-- Eliminate the square root before extracting coefficients.
theorem OMA.solution : type_of% @OMA.S_oeis_a128057.main := by
  intro S G s _ g n hn
  obtain ⟨m,rfl⟩ := le_iff_exists_add'.mp hn
  have h : 2*S^2*(G*S)*d⁄dX ℚ G =
      (2*S^2*d⁄dX ℚ (G*S) - d⁄dX ℚ (S^2)*(G*S))*G := by simp; ring
  rw [s,g] at h
  have u := congr(d⁄dX ℚ $h)
  simp [← map_ofNat C,Derivation.leibniz] at h u
  simp only [map_ofNat] at h u
  let A := d⁄dX ℚ G
  let B := d⁄dX ℚ A
  have e : (5*X+20*X^3)*B+(44*X^2-4)*A+4*G = 0 := by
    apply mul_left_cancel₀ (a:=2*(1+X)) (ne_of_apply_ne constantCoeff (by simp [← map_ofNat C]))
    unfold B A
    linear_combination 5*X*u-4*h
  apply_fun coeff (m+1) at e
  rcases m with _|_|m <;>
    simp [A,B,sub_mul,add_mul,mul_assoc,← map_ofNat C,coeff_X_pow_mul',
      -coeff_zero_eq_constantCoeff,coeff_derivative] at e ⊢ <;> grind
