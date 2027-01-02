import OMAStatements.S_oeis_a126932

open OMA.S_oeis_a126932 PowerSeries

theorem bh :
    (PowerSeries.binomialSeries ℚ (1 / 2 : ℚ)) ^ 2 = (1 : PowerSeries ℚ) + X := by
  rw [pow_two, ← binomialSeries_add,
    show (1 / 2 : ℚ) + 1 / 2 = (1 : ℕ) by norm_num, binomialSeries_nat, pow_one]

theorem rs :
    root ^ 2 = (1 + X) * (1 - C 3 * X) := by
  rw [root, mul_pow, ← map_pow, bh, map_add, map_one, rescale_X, map_neg]
  ring

theorem rd :
    (1 + X) * (1 - C 3 * X) * derivative ℚ root + (1 + C 3 * X) * root = 0 := by
  have h : 2 * root * derivative ℚ root = -2 * (1 + C 3 * X) := by
    calc
      _ = derivative ℚ (root ^ 2) := by rw [derivative_pow]; norm_num
      _ = _ := by
        rw [rs]
        simp [Derivation.leibniz, smul_eq_mul]
        simp only [map_ofNat]
        ring
  have htwo : (2 : PowerSeries ℚ) ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    norm_num only [map_ofNat, map_zero] at hc
  refine (mul_eq_zero.mp (show (2 : PowerSeries ℚ) * _ = 0 from ?_)).resolve_left htwo
  linear_combination root * h - 2 * derivative ℚ root * rs

theorem dr :
    C 2 * (C 2 - C 13 * X + C 21 * X ^ 2) * generatingFunction =
      root + C 3 * (1 - C 3 * X) := by
  have h : constantCoeff (C 2 * (C 2 - C 13 * X + C 21 * X ^ 2) : PowerSeries ℚ) ≠ 0 := by
    norm_num
  rw [generatingFunction, mul_left_comm, PowerSeries.mul_inv_cancel _ h, mul_one]

theorem de :
    (C 2 - C 11 * X + C 8 * X ^ 2 + C 21 * X ^ 3) * derivative ℚ generatingFunction
      + (C 21 * X ^ 2 + C 28 * X - C 11) * generatingFunction + C 3 = 0 := by
  let R : PowerSeries ℚ := 1 - C 3 * X
  have hR : (C 2 * R : PowerSeries ℚ) ≠ 0 := by
    intro h
    have hc := congrArg constantCoeff h
    norm_num [R] at hc
  refine (mul_eq_zero.mp (show C 2 * R * _ = 0 from ?_)).resolve_left hR
  have h := congrArg (derivative ℚ) dr
  simp [Derivation.leibniz, smul_eq_mul, pow_two] at h
  dsimp only [R]
  have hd := dr
  have hr := rd
  simp only [map_ofNat] at h hd hr ⊢
  linear_combination (1 - 3 * X) * (1 + X) * h + (1 + 3 * X) * hd + hr

theorem OMA.solution : type_of% @OMA.S_oeis_a126932.main := by
  rintro (_|_|_|n) hn <;> try omega
  have h := congrArg (coeff (n + 2)) de
  cases n <;>
    simp [a,add_mul,sub_mul,pow_succ,mul_assoc,coeff_C_mul,coeff_succ_X_mul,
      coeff_derivative] at h ⊢ <;> linear_combination h
