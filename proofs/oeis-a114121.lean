import OMAStatements.S_oeis_a114121

open PowerSeries

-- Take two consecutive coefficients of the relation defining G.
theorem OMA.solution : type_of% @OMA.S_oeis_a114121.main := fun
  | S, G, s, _, g, m+3, _ => by
    have d := congrArg (d⁄dX ℚ) (show S*S = 1-4 • X by grind)
    simp [Derivation.leibniz, -nsmul_eq_mul] at d
    have r := congrArg (coeff (m+2)) (show 2 • d⁄dX ℚ S + 4 • S = 8 • (X*d⁄dX ℚ S) by grind)
    have v k := congrArg (coeff (k+2)) g
    simp [← map_ofNat (C (R := ℚ)), sub_mul, mul_assoc, coeff_one,
      coeff_derivative] at v r ⊢
    linear_combination (norm := (push_cast; ring)) ((m+3)*v (m+1) - (4*m+6)*v m + r/2)/2
