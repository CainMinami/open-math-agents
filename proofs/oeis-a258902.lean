import OMAStatements.S_oeis_a258902

-- Credit: @AngelHS12

open PowerSeries OMA.S_oeis_a258902 in
-- Implicit differentiation gives a second-order equation after clearing the Jacobian.
theorem OMA.solution : type_of% @OMA.S_oeis_a258902.main := by
  intro A c h n hn
  have z : 1-A-A^2 ≠ 0 := ne_of_apply_ne constantCoeff (by simp [c])
  have t : C (1/2 : ℚ)*2 = (1 : ℚ⟦X⟧) := by
    rw [← map_ofNat C 2,← map_mul]; norm_num
  have u : C (1/3 : ℚ)*3 = (1 : ℚ⟦X⟧) := by
    rw [← map_ofNat C 3,← map_mul]; norm_num
  have g : 6*A-3*A^2-2*A^3 = 6*X := by grind
  have d := congr(d⁄dX ℚ $h)
  simp [Derivation.leibniz_pow,← mul_assoc] at d t u
  have r : (1-A-A^2)*d⁄dX ℚ A = 1 := by
    rw [t,u] at d
    linear_combination d
  have e := congr(d⁄dX ℚ $r)
  simp [Derivation.leibniz_pow] at e
  let B := 1-A-A^2
  let T : ℚ⟦X⟧ := 19-42*X-36*X^2
  let F := d⁄dX ℚ A
  have eq : 19*d⁄dX ℚ F - 42*(X*d⁄dX ℚ F) - 36*(X^2*d⁄dX ℚ F) -
      21*F - 36*(X*F) + 4*A + 2 = 0 := by
    apply mul_left_cancel₀ (pow_ne_zero 3 z)
    dsimp [F]
    linear_combination (norm := (dsimp [T,B,F];ring))
      B^2*T*e + (T*(1+2*A)*(B*F+1)-B^2*(21+36*X))*r +
      ((7+6*X+6*A-3*A^2-2*A^3)*(1+2*A)+6*B^2)*g
  obtain ⟨m,rfl⟩ := le_iff_exists_add'.mp hn
  have w := congr(coeff (m+1) $eq)
  simp [a,Nat.factorial_succ (m+2),Nat.factorial_succ (m+1)]
  rcases m with _|m <;>
    simp [F,← map_ofNat C,coeff_derivative,coeff_X_pow_mul'] at w ⊢
  · linear_combination w
  · linear_combination (↑(m+2).factorial : ℚ)*w
