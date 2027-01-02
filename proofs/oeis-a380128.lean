import OMAStatements.S_oeis_a380128

open PowerSeries OMA.S_oeis_a380128

/-! For fixed m, the coefficient of B / C^k equals the generalized
binomial coefficient (2m-k choose m). The Catalan equation gives the
same two-step recursion as Pascal's rule, even for negative exponents. -/

lemma diagonal (k : ℕ) : ∀ m, coeff m (cbGF * catGF⁻¹^k) =
    coeff m (binomialSeries ℚ (((2*m:ℕ):ℤ)-k)) := by
  have C : catGF = 1 + X * catGF ^ 2 := by
    ext n
    cases n <;> simp [catGF, pow_two, catalan_succ']
    simp [coeff_mul]
  have I : catGF⁻¹ = 1-X*catGF := by
    apply left_inv_eq_right_inv (PowerSeries.inv_mul_cancel catGF (by simp [catGF]))
    linear_combination C
  have N (n m : ℕ) : coeff m (binomialSeries ℚ (n:ℤ)) = n.choose m := by
    rw [binomialSeries_coeff, Ring.choose_natCast]
    simp
  induction k using Nat.twoStepInduction with
  | zero =>
    intro m
    rw [Nat.cast_zero, sub_zero, N]
    simp [cbGF, Nat.centralBinom]
  | one =>
    have D : cbGF = d⁄dX ℚ (X*catGF) := by
      ext m
      rw [coeff_derivative, coeff_succ_X_mul]
      simp [cbGF, catGF, ← succ_mul_catalan_eq_centralBinom, mul_comm]
    have a := congrArg (d⁄dX ℚ) (show X*catGF = X+(X*catGF)^2 by linear_combination X*C)
    rw [map_add, derivative_X, derivative_pow, ← D] at a
    intro m
    have h := congrArg (coeff m) (show 2 • (cbGF*catGF⁻¹) = cbGF+1 by
      rw [I]; simp at a; grind)
    cases m with
    | zero => simp [I, cbGF]
    | succ m =>
      rw [show ((2*(m+1):ℕ):ℤ)-(1:ℕ) = ((2*m+1:ℕ):ℤ) by omega, N, pow_one]
      have e : coeff (m+1) cbGF = ((2*(m+1)).choose (m+1) : ℚ) := by simp [cbGF, Nat.centralBinom]
      rw [show 2*(m+1) = 2*m+1+1 by ring, Nat.choose_succ_succ, Nat.choose_symm_half] at e
      rw [Nat.choose_symm_half]
      simp [e, -nsmul_eq_mul] at h
      rw [two_smul] at h
      linarith
  | more k ih jh =>
    have R : cbGF * catGF⁻¹^(k+2) =
        cbGF * catGF⁻¹^(k+1) - X*(cbGF * catGF⁻¹^k) := by
      rw [pow_add, show catGF⁻¹^2 = catGF⁻¹-X by rw [I]; linear_combination -X*C, pow_succ]
      ring
    intro m
    rw [R, map_sub, jh]
    cases m with
    | zero => simp
    | succ m =>
      rw [coeff_succ_X_mul, ih]
      let d : ℤ := ((2*m:ℕ):ℤ)-k
      rw [show ((2*(m+1):ℕ):ℤ)-((k+2:ℕ):ℤ) = d by unfold d; omega,
        show ((2*(m+1):ℕ):ℤ)-((k+1:ℕ):ℤ) = d+((1:ℕ):ℤ) by unfold d; omega,
        binomialSeries_add, binomialSeries_nat, pow_one, mul_add, mul_one, map_add,
        coeff_succ_mul_X, add_sub_cancel_right]

theorem OMA.solution : type_of% @OMA.S_oeis_a380128.main := by
  intro n k h
  rw [T, show catGF⁻¹*cbGF*(X*catGF⁻¹)^k = X^k*(cbGF*catGF⁻¹^(k+1)) by ring,
    coeff_X_pow_mul', if_pos h, diagonal, sub_eq_neg_add, binomialSeries_add,
    ← rescale_neg_one_invOneSubPow, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_rescale, invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk,
    Nat.choose_symm_add, binomialSeries_coeff, Ring.choose_natCast, Nat.mul_sub]
  simp
  ring
