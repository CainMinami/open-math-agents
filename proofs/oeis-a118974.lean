import OMAStatements.S_oeis_a118974

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a118974.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c73ac2880df97f53198524ada47b44565d33a98e/proofs/oeis-a026031.lean (via LTS Wiki)

open PowerSeries OMA.S_oeis_a118974

theorem OMA.solution : type_of% @OMA.S_oeis_a118974.main := λ
  | k+4, _ => by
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
    have q : D (D (D A)) * (C 136 * X ^ 3 - C 612 * X ^ 4 + C 204 * X ^ 5 + C 272 * X ^ 6) - D (D A) * (C 792 * X ^ 2 - C 2544 * X ^ 3 + C 372 * X ^ 4 - C 456 * X ^ 5) + D A * (C 2064 * X - C 6000 * X ^ 2 + C 672 * X ^ 3 - C 192 * X ^ 4) - A * (C 2064 - C 6720 * X + C 720 * X ^ 2 - C 48 * X ^ 3) =
        -C 96 * X ^ 4 - C 576 * X ^ 5 := mul_left_cancel₀ (a := (X + 2) ^ 4 * (X ^ 2 + 1) ^ 2) (λ z ↦ by simpa [map_ofNat] using congr(constantCoeff $z)) (by
      have h := o (-2 * X - X ^ 2 - 2 * X ^ 3 - X ^ 4) (A * (8 - 6 * X ^ 2 - 2 * X ^ 3) - (2 * X - 3 * X ^ 2 - 4 * X ^ 3 + 3 * X ^ 4 + 2 * X ^ 5)) (by rw [← e, mul_assoc, PowerSeries.inv_mul_cancel]; ring; simp [map_ofNat])
      have u := congr(D $h)
      have v := congr(D $u)
      simp [D, s, R, ← map_ofNat C] at h u v
      simp only [map_ofNat] at *
      linear_combination (-17 * X ^ 2 * (X + 2) ^ 2 * (X ^ 2 + 1)) * v + (2 * X * (X + 2) * (109 * X ^ 3 + 150 * X ^ 2 + 92 * X + 116)) * u + (-1032-X*(1544+X*(2272+X*(2244+810*X)))) * h)
    have c := congr(coeff (k+6) $q)
    simp [coeff_mul_X_pow', D, coeff_derivative, mul_add, mul_sub, ← mul_assoc] at c ⊢
    linear_combination c / 4
