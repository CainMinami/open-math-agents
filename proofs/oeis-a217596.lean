import OMAStatements.S_oeis_a217596


open PowerSeries OMA.S_oeis_a217596 in
-- Eliminate the inverse series using the first two derivatives of the defining cubic.
theorem OMA.solution : type_of% @OMA.S_oeis_a217596.main := by
  intro R G c h g n hn
  have z : 1-2*R-3*R^2 ≠ 0 := by
    rw [coeff_zero_eq_constantCoeff_apply] at c
    exact ne_of_apply_ne constantCoeff (by simp [c])
  have a : G = 1-R-R^2 := by
    apply mul_right_cancel₀ (show R ≠ 0 by
      rintro rfl
      simpa using congr(coeff 1 $g))
    linear_combination g-h
  have d := congr(d⁄dX ℚ $h)
  simp [Derivation.leibniz_pow] at d
  have r : (1-2*R-3*R^2)*d⁄dX ℚ R = 1 := by linear_combination d
  have e := congr(d⁄dX ℚ $r)
  have t (m : ℕ) [m.AtLeastTwo] : d⁄dX ℚ (OfNat.ofNat m) = 0 := Derivation.map_natCast _ m
  simp [Derivation.leibniz_pow,t] at e
  have u : (25-125*X-69*X^2+81*X^3)*d⁄dX ℚ (d⁄dX ℚ G) -
      (40+168*X)*d⁄dX ℚ G + (90+18*X)*G = 30+6*X := by
    rw [a,← h]
    simp [Derivation.leibniz_pow,t]
    apply mul_left_cancel₀ (pow_ne_zero 3 z)
    let f := R-R^2-R^3
    let T := 25-125*f-69*f^2+81*f^3
    let B := 1-2*R-3*R^2
    let U := 1+2*R
    linear_combination (norm := (dsimp [T,B,U,f];ring))
      -T*U*B^2*e + (-T*(U*(2+6*R)+2*B)*(B*d⁄dX ℚ R+1)+(40+168*f)*U*B^2)*r
  obtain ⟨m,rfl⟩ := le_iff_exists_add'.mp hn
  have q := congr(coeff (m+2) $u)
  rcases m with _|m <;>
    simp [add_mul,sub_mul,mul_assoc,← map_ofNat C,coeff_X_pow_mul',coeff_derivative] at q ⊢ <;>
    linear_combination q
