import OMAStatements.S_oeis_a116387


set_option maxHeartbeats 800000 in
open PowerSeries OMA.S_oeis_a116387 in
-- Eliminate the square root before extracting coefficients.
theorem OMA.solution : type_of% @OMA.S_oeis_a116387.main := by
  intro S M G s c t g n hn
  obtain ⟨m,rfl⟩ := le_iff_exists_add'.mp hn
  let V := 1-2*(1-2*X-4*X^2)*G
  have b : V*S = 4*X^2+X-1 := by
    unfold V
    have l : (2:ℚ⟦X⟧) ≠ 0 := ne_of_apply_ne constantCoeff (by simp [← map_ofNat C])
    apply mul_left_cancel₀ (mul_ne_zero l (pow_ne_zero 2 X_ne_zero))
    linear_combination (4*X^2+X-1-S)*(2*X^2*g+G*S*t)+G*S*s
  have h : 2*S^2*(V*S)*d⁄dX ℚ V =
      (2*S^2*d⁄dX ℚ (V*S) - d⁄dX ℚ (S^2)*(V*S))*V := by simp; ring
  rw [s,b] at h
  have u := congr(d⁄dX ℚ $h)
  simp [V,← map_ofNat C,Derivation.leibniz] at h u
  simp only [map_ofNat] at h u
  let A := d⁄dX ℚ G
  let B := d⁄dX ℚ A
  have e : (68*X+68*X^2-1564*X^3-68*X^4+5576*X^5+4080*X^6)*B+
      (584*X+2132*X^2-2888*X^3+11712*X^4+17280*X^5-500)*A+
      (1000+2016*X-280*X^2+9120*X^4)*G = 120*X^2-864*X := by
    apply mul_left_cancel₀ (a:=4*X^2+X-1) (ne_of_apply_ne constantCoeff (by simp [← map_ofNat C]))
    unfold B A
    linear_combination (125+235*X)*h-(17*X+85*X^2)*u
  apply_fun coeff (m+4) at e
  rcases m with _|_|m <;>
    simp [A,B,sub_mul,add_mul,mul_assoc,← map_ofNat C,coeff_X_pow_mul',
      -coeff_zero_eq_constantCoeff,coeff_derivative] at e ⊢ <;> grind
