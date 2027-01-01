import OMAStatements.S_oeis_a106271

-- Credit: @vavo. Uses the generating-function identities from @Genbox's proof.
-- Combining the derivatives directly gives the equation in coefficient-ready form.

open PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a106271.main :=
  fun | S, c, G, hS, _, hc, h3, m+2, _ => by
          have hG : (2*X - 2*X^2)*G = -1 + 4*X + (1)*S := by
            linear_combination (2*X)*h3 + (S)*hc + (-1)*hS
          have t (i : ℕ) : coeff i (X * d⁄dX ℚ G) = i * coeff i G := by
            cases i <;> simp [coeff_derivative, mul_comm]
          have h1 := congr(d⁄dX ℚ $hS)
          have h2 := congr(d⁄dX ℚ $hG)
          simp [← map_ofNat C] at h1 h2
          simp only [map_ofNat] at h1 h2
          let H := X*d⁄dX ℚ G
          have key : 4 * H - 20 * (X * H) +
              16 * (X ^ 2 * H) + 4 * G - 16 * (X * G) + 24 * (X ^ 2 * G) =
                4 - 16 * X := by
            linear_combination (2 - 8 * X) * h2 + 4 * hG + S * h1 - 2 * d⁄dX ℚ S * hS
          have h := congrArg (coeff (m+2)) key
          simp [H, ← map_ofNat C, coeff_C_mul, t, coeff_X_pow_mul'] at h ⊢
          linear_combination h/(4)
