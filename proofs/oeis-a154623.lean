import OMAStatements.S_oeis_a154623

open PowerSeries

-- Eliminate the square of T from its differentiated defining relation.
theorem OMA.solution : type_of% @OMA.S_oeis_a154623.main := fun
  | T, G, t, _, g, m+2, _ => by
    have d := congrArg (d⁄dX ℚ) t
    simp [← map_ofNat (C (R := ℚ)), Derivation.leibniz] at d
    simp only [map_ofNat] at d
    have h := congrArg (coeff (m+1)) (show
        2*(1-5*X)*(1-9*X)*d⁄dX ℚ T + 4*T = 0 by
      linear_combination (1-5*X)*T*d - (2*(1-5*X)*d⁄dX ℚ T-5*T)*t)
    cases m <;> simp [sub_mul, mul_assoc, coeff_derivative, -coeff_zero_eq_constantCoeff, coeff_zero_X_mul,
      show T = 3-2*G by linear_combination g, ← map_ofNat (C (R := ℚ))] at h ⊢ <;>
      linarith only [h]
