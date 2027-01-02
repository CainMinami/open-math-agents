import OMAStatements.S_oeis_a162477

open PowerSeries

-- Absorb the denominator into B, so B² is a quartic.
theorem OMA.solution : type_of% @OMA.S_oeis_a162477.main := fun
  | T, G, s, _, g, m+4, _ => by
    let B := (1-X)^2*T
    let P : ℚ⟦X⟧ := 1-8*X+6*X^2-4*X^3+X^4
    have b : B^2 = P := by unfold B P; linear_combination s
    have h := congrArg (coeff (m+4)) (show 2*P*d⁄dX ℚ B = d⁄dX ℚ P*B by
      rw [← b]; simp; ring)
    unfold P at h
    simp [add_mul, sub_mul, mul_assoc, coeff_X_pow_mul', coeff_derivative,
      ← map_ofNat (C (R := ℚ))] at h
    have e : B = 1-2*X+X^2-2*X*G := by unfold B; linear_combination g
    rcases m with _ | _ | m <;>
      simp [e, coeff_one, coeff_X_pow, mul_assoc, ← map_ofNat (C (R := ℚ))] at h ⊢ <;>
      linarith only [h]
