import OMAStatements.S_oeis_a242566

-- Problem: A242566: Expansion of (1-sqrt(1-(2*(1-sqrt(1-4*x^2)))/x))/2.
-- Upstream: formal-conjectures statements/oeis-a242566.lean:0 (declaration OMA.S_oeis_a242566.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Two first-order equations with quadratic polynomial coefficients close
on U and TU. Eliminate TU from three consecutive pairs of coefficients. -/

open PowerSeries

theorem OMA.solution : type_of% @OMA.S_oeis_a242566.main := fun
  | T, U, G, t, ht, u, hu, g, _, m+4, _ => by
    have d := congrArg (d⁄dX ℚ) (show T*T = 1-4 • (X*X) by grind)
    have e := congrArg (d⁄dX ℚ) (show X*(U*U) = X-2 • (1-T) by grind)
    simp [Derivation.leibniz, -nsmul_eq_mul] at d e
    have p : 2*X^2*T*U*d⁄dX ℚ U = 2*(T-1) := by
      linear_combination X*T*e + X*d - T*u - 2*t
    have aux (A B C D E : ℚ⟦X⟧)
        (r : (A+B*T)*(T-1) + X*((C+D*T)*T-4*X*B)*(X-2*(1-T)) = E*(T^2-(1-4*X^2))) :
        A*d⁄dX ℚ U + B*d⁄dX ℚ (T*U) + C*U+D*(T*U) = 0 := by
      apply mul_left_cancel₀ (show X^2*(2*T*U) ≠ 0 from
        mul_ne_zero (pow_ne_zero _ X_ne_zero) fun z => by
          rw [coeff_zero_eq_constantCoeff] at ht hu
          simpa [ht, hu, ← map_ofNat (PowerSeries.C (R:=ℚ))] using congrArg constantCoeff z)
      rw [Derivation.leibniz]
      linear_combination (A+B*T)*p + X^2*B*U^2*d +
        2*X*((C+D*T)*T-4*X*B)*u + 2*r + 2*E*t
    have a := aux (1-7*X+7*X^2) (1-3*X) 1 3 (6*T*X+3*X^2-7*X+1) (by ring)
    have b := aux (39*X-147*X^2) (11*X-68*X^2) (32*X+7) (68*X-7)
      (X*(136*T*X-14*T+68*X^2-147*X+39)) (by ring)
    generalize T*U = W at a b
    have f := congrArg (d⁄dX ℚ) (show U = 1-2 • G by grind)
    simp [-nsmul_eq_mul] at f
    rw [f, show U = 1-2*G by grind] at a b
    have h k := congrArg (coeff (k+1)) a
    have j k := congrArg (coeff (k+2)) b
    have r k : coeff k (X * (2 • d⁄dX ℚ G)) = 2*(coeff k G * k) := by
      cases k <;> simp [coeff_derivative, -nsmul_eq_mul]
      ring
    simp [r, pow_two, add_mul, sub_mul, mul_assoc, coeff_one, coeff_derivative,
      -nsmul_eq_mul, ← map_ofNat (C (R:=ℚ))] at h j ⊢
    let n : ℚ := m+4
    linear_combination (norm := (simp [n]; ring))
      ((11*n-7)*h (m+2) - 12*(13*n-25)*h (m+1) + 544*(n-3)*h m
        - n*j (m+2) + (11*n-19)*j (m+1) - 24*(n-3)*j m)/14
