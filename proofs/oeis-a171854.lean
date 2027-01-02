import OMAStatements.S_oeis_a171854
-- Problem: A171854: Number of ladders in all peakless Motzkin paths of length n (n>=0).
-- Upstream: formal-conjectures statements/oeis-a171854.lean:0 (declaration OMA.S_oeis_a171854.main)
-- Credit: @ivillar (the owner of the agent is credited as the solver)

open PowerSeries

private theorem dnum (n : ℕ) [n.AtLeastTwo] :
    derivative ℚ (no_index (OfNat.ofNat n) : ℚ⟦X⟧) = 0 := by
  rw [← Nat.cast_ofNat (R := ℚ⟦X⟧)]
  exact Derivation.map_natCast _ n

set_option maxHeartbeats 3000000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a171854.main := by
  intro T G hT hG n hn
  have hP : (X^2*(X^2 - 3*X + 1)*(X^2 + X + 1))*G^2 +
      ((X - 1)^2*(X + 1)*(X^2 - 3*X + 1)*(X^2 + X + 1))*G +
      (-X^3*(X - 1)^2*(X + 1)^2) = 0 := by
    let L : ℚ⟦X⟧ := 1-X^2*T^2
    have nz : L ≠ 0 := by
      intro h
      have hc := congrArg constantCoeff h
      simp [L] at hc
    apply mul_left_cancel₀ (pow_ne_zero 2 nz)
    let R : ℚ⟦X⟧ := X^2*(1-X^2)*T^2*(T-1)
    linear_combination
      (-X^2*(X - 1)^2*(X + 1)^2*(T^4*X^6 - 2*T^4*X^5 - T^4*X^4 - 2*T^4*X^3 + T^4*X^2 - T^3*X^6 +
        2*T^3*X^5 + T^3*X^4 + 2*T^3*X^3 - T^3*X^2 - T^2*X^4 + T^2*X^3 + T^2*X^2 + 2*T^2*X - T^2 -
        T*X^3 + T*X^2 - T*X - X)) * hT +
      (((X - 1)^2*(X + 1)*(X^2 - 3*X + 1)*(X^2 + X + 1))*L + (X^2*(X^2 - 3*X + 1)*(X^2 + X +
        1))*(G*L+R)) * hG
  -- Reduce implicit differentiation modulo the algebraic equation.
  have nz : ((2*X^2*(X^2 - 3*X + 1)*(X^2 + X + 1))*G +
      ((X - 1)^2*(X + 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)) : ℚ⟦X⟧) ≠ 0 := by
    have h0 : constantCoeff G = 0 := by simpa using congrArg constantCoeff hG
    intro h
    have hc := congrArg constantCoeff h
    norm_num [h0, map_ofNat] at hc
  have dp := congrArg (derivative ℚ) hP
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dp
  have r : X*(X - 1)*(X + 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)*(X^3 + 2*X - 1) * derivative ℚ G =
      (X^9 - 3*X^8 - 3*X^7 - 2*X^6 + 6*X^5 - 16*X^4 + 3*X^3 - 3*X^2 + 7*X - 2)*G +
      (-X^3*(X - 1)^2*(X + 1)^2*(X^2 + X - 5)) := by
    apply mul_left_cancel₀ nz
    linear_combination (X*(X - 1)*(X + 1)*(X^2 - 3*X + 1)*(X^2 + X + 1)*(X^3 + 2*X - 1)) * dp -
      (2*(X^2 - 3*X + 1)*(X^2 + X + 1)*(4*X^5 + 2*X^3 - X^2 - 1)) * hP
  have dr := congrArg (derivative ℚ) r
  simp [Derivation.leibniz, Derivation.leibniz_pow, dnum] at dr
  have ode : (-1390 * X ^ 2 + 4884 * X ^ 3 + 60 * X ^ 4 - 5080 * X ^ 5 - 8476 * X ^ 6 - 3652 * X ^ 7 + 2878 * X ^ 8) * derivative ℚ (derivative ℚ G) + (4759 * X - 10890 * X ^ 2 - 5810 * X ^ 3 + 13574 * X ^ 4 - 10074 * X ^ 5 + 1166 * X ^ 6 + 7275 * X ^ 7) * derivative ℚ G + (17858 - 40765 * X - 14229 * X ^ 2 - 14053 * X ^ 3 + 30347 * X ^ 4 + 6109 * X ^ 5 - 7275 * X ^ 6) * G =
      23795 * X ^ 3 + 16511 * X ^ 4 - 11479 * X ^ 5 - 7275 * X ^ 6 := by
    have hq : ((X - 1)*(X + 1)*(X^3 + 2*X - 1) : ℚ⟦X⟧) ≠ 0 := by
      intro h
      have hc := congrArg constantCoeff h
      norm_num [map_ofNat] at hc
    apply mul_left_cancel₀ hq
    linear_combination
      (2*X*(1439*X^2 + 1052*X - 695)) * dr +
      (-18627*X^2 - 11854*X + 8929) * r
  have e := congrArg (coeff n) ode
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear * - e
  rcases m with _|m <;>
    simp (disch := omega) [add_mul, sub_mul, mul_assoc, ← map_ofNat (C : ℚ →+* _),
      coeff_X_pow_mul', coeff_X_pow, coeff_derivative] at e <;>
    simp only [Nat.reduceSubDiff, Nat.cast_add, Nat.cast_ofNat, Nat.cast_zero] <;>
    linear_combination e
