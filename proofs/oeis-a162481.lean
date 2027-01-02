import OMAStatements.S_oeis_a162481

open PowerSeries

-- Cancel the common square of 1-X before extracting coefficients.
theorem OMA.solution : type_of% @OMA.S_oeis_a162481.main := fun
  | T, G, t, _, g, m+4, _ => by
    have d := congrArg (d⁄dX ℚ) t
    simp [← map_ofNat (C (R := ℚ)), Derivation.leibniz] at d
    simp only [map_ofNat] at d
    have h := congrArg (coeff (m+4)) (show
        2*(1-X)*((1-X)^3-4*X)*d⁄dX ℚ T = (-4-8*X)*T by
      linear_combination (1-X)*T*d - (2*(1-X)*d⁄dX ℚ T-3*T)*t)
    simp [pow_succ, sub_mul, mul_assoc, coeff_derivative, ← map_ofNat (C (R := ℚ))] at h
    simp [show T = 1-2*X*G by linear_combination g, coeff_one, mul_assoc,
      ← map_ofNat (C (R := ℚ))] at h ⊢
    linarith only [h]
