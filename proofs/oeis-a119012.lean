import OMAStatements.S_oeis_a119012

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a119012.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026031.lean (via LTS Wiki)

open PowerSeries OMA.S_oeis_a119012

theorem OMA.solution : type_of% @OMA.S_oeis_a119012.main := λ
  | k+3, _ => by
    let D := d⁄dX ℚ
    have o V T (q : T = V * S) :
        2 * S ^ 2 * V * D T = (2 * S ^ 2 * D V + V * D (S ^ 2)) * T := by
      simp [q, D]; ring
    have s : S ^ 2 = R := by
      rw [S, ← coe_substAlgHom (.of_constantCoeff_zero' (by simp [R])),
        ← map_pow, sq, ← binomialSeries_add,
        show (1/2+1/2:ℚ)=(1:ℕ) by norm_num, binomialSeries_nat]
      simp [substAlgHom_X]
    unfold a
    generalize e : (_ * _⁻¹ : ℚ⟦X⟧) = A
    have q : D (D (D A)) * (C 24 * X ^ 2 - C 84 * X ^ 3 - C 48 * X ^ 4) - D (D A) * (C 112 * X - C 200 * X ^ 2 + C 88 * X ^ 3) + D A * (C 160 - C 336 * X + C 8 * X ^ 2) + A * (C 320 - C 8 * X) =
        0 := mul_left_cancel₀ (a := -(1-3*X-2*X^2+X^3)^2*(1-4*X)^3*(2+X)^3) (λ z ↦ by simpa [map_ofNat] using congr(constantCoeff $z)) (by
      have h := o (1 - 3 * X - 2 * X ^ 2 + X ^ 3) (A * (8 - 24 * X - 30 * X ^ 2 - 8 * X ^ 3) - (-1 + 5 * X - 2 * X ^ 2 - 7 * X ^ 3 - 4 * X ^ 4)) (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
      have u := congr(D $h)
      have v := congr(D $u)
      simp [D, s, R, ← map_ofNat C] at h u v
      simp only [map_ofNat] at *
      linear_combination (-3*X^2*(1-3*X-2*X^2+X^3)*(1-4*X)^2*(2+X)^2) * v + (X*(X+2)*(4*X-1)*(140*X^5-53*X^4-758*X^3-299*X^2+242*X-28))*u + (-80+X*(1136-X*(4478+X*(256-X*(16896+X*(10508-X*(2220+1904*X)))))))*h)
    have c := congr(coeff (k+4) $q)
    simp [coeff_mul_X_pow', D, coeff_derivative, mul_add, mul_sub, ← mul_assoc] at c ⊢
    linear_combination c/4
