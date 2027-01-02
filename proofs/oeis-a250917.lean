import OMAStatements.S_oeis_a250917

-- Problem: A250917: Expansion of e.g.f. exp( x*C(x)^3 ) where C(x) = (1 - sqrt(1-4*x))/(2*x) is the g.f. of the Catalan numbers, A000108.
-- Upstream: formal-conjectures statements/oeis-a250917.lean:0 (declaration OMA.S_oeis_a250917.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

/-! Couple G to W = G/S. Their first-order system gives two short
coefficient recurrences. Eliminate W between six shifts of the first
and five of the second, then restore the factorials of the e.g.f. -/

open PowerSeries OMA.S_oeis_a250917

set_option maxHeartbeats 1800000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a250917.main := fun
  | S, c, U, G, s, h, hc, u, g, m+5, _ => by
    let W := Ring.inverse S * G
    have w : S * W = G := Ring.mul_inverse_cancel_left _ _ (by
      rw [isUnit_iff_constantCoeff, ← coeff_zero_eq_constantCoeff_apply, h]; simp)
    have dG : d⁄dX ℚ G = G * d⁄dX ℚ U := by
      rw [g, derivative_subst (HasSubst.of_constantCoeff_zero' (by simp [u])), derivative_exp]
    have t : 8*X^2*U = 4-12*X+4*(X-1)*S := by
      rw [u]
      linear_combination (4*X^2*c^2 + 2*X*c*(1-S) + (1-S)^2)*hc + (3-S)*s
    have dt := congrArg (d⁄dX ℚ) t
    have ds := congrArg (d⁄dX ℚ) (show S*S = 1-4*X by linear_combination s)
    have dw := congrArg (d⁄dX ℚ) w
    simp [Derivation.leibniz, ← map_ofNat (C (R := ℚ))] at dt ds dw
    simp only [map_ofNat] at dt ds
    have j : 2*X^3*S*d⁄dX ℚ U = (3*X-2)*S + (2*X^2-7*X+2) := by
      apply mul_left_cancel₀ (show (4 : ℚ⟦X⟧) ≠ 0 from fun z => by
        simpa [← map_ofNat (C (R := ℚ))] using congrArg constantCoeff z)
      linear_combination X*S*dt - 2*S*t - (4*X-8)*s + 2*X*(X-1)*ds
    have p : 2*X^2*(X*d⁄dX ℚ G) = (3*X-2)*G + (2*X^2-7*X+2)*W := by
      rw [dG, ← w]
      linear_combination W*j
    have q : (2*X^2-8*X^3)*(X*d⁄dX ℚ W) =
        (2*X^2-7*X+2)*G + (11*X-2-12*X^2+4*X^3)*W := by
      linear_combination 2*X^3*S*dw + S*p - X^3*W*ds +
        (2*X^2-7*X+2-(3*X-2)*S)*w - (2*X^3*d⁄dX ℚ W-(3*X-2)*W)*s
    have e (F : ℚ⟦X⟧) (i : ℕ) : coeff i (X*d⁄dX ℚ F) = coeff i F * i := by
      cases i <;> simp [coeff_derivative]
    have r i := congrArg (coeff (i+2)) p
    have v i := congrArg (coeff (i+3)) q
    simp [add_mul, sub_mul, mul_assoc, coeff_X_pow_mul', e, ← map_ofNat (C (R := ℚ))] at r v
    simp [a, Nat.factorial_succ]
    linear_combination (norm := (push_cast; ring))
      (m.factorial : ℚ)*(m+1)*(m+2)/4 *
        (24*(2*m+1)*r m - 12*(6*m^2+34*m+57)*r (m+1)
         - 2*(4*m^3+37*m^2+54*m-105)*r (m+2) + (2*m^3+36*m^2+97*m+9)*r (m+3)
         - 11*(m+3)^2*r (m+4) + 2*(m+3)*(m+4)*(r (m+5)+v (m+4))
         - 12*v m + 6*(3*m+19)*v (m+1) + (2*m^2-45*m-165)*v (m+2)
         - (m+3)*(7*m+17)*v (m+3))
