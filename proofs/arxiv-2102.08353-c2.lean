import OMAStatements.S_arxiv_2102_08353_c2

open OMA.S_arxiv_2102_08353_c2 Polynomial

theorem OMA.solution : type_of% @OMA.S_arxiv_2102_08353_c2.main := by
  constructor
  · intro j hj
    have hhalf : C (1 / 2 : ℝ) * C 2 = (1 : ℝ[X]) := by
      rw [← C_mul]
      norm_num
    have hthree : C (3 / 2 : ℝ) = C (1 / 2) * C 3 := by
      rw [← C_mul]
      congr 1
      norm_num
    have hc2 : C (2 : ℝ) = (2 : ℝ[X]) := by exact map_ofNat C 2
    have hc3 : C (3 : ℝ) = (3 : ℝ[X]) := by exact map_ofNat C 3
    have hc4 : C (4 : ℝ) = (4 : ℝ[X]) := by exact map_ofNat C 4
    have hc6 : C (6 : ℝ) = (6 : ℝ[X]) := by exact map_ofNat C 6
    have hc12 : C (12 : ℝ) = (12 : ℝ[X]) := by exact map_ofNat C 12
    rw [hc2] at hhalf
    rw [hc3] at hthree
    interval_cases j <;>
      simp [h, L, derivative_sub, derivative_add, derivative_mul, derivative_pow] <;>
      push_cast <;>
      norm_num <;>
      push_cast <;>
      try ring
    all_goals simp only [hc2, hc3, hc4, hc6, hc12, hthree]
    · linear_combination -X ^ 2 * hhalf
    · linear_combination -6 * X * hhalf
    · linear_combination (-2 * X ^ 4 + 12 * X ^ 2) * hhalf
  · intro p μ hp he
    have hc : p.coeff p.natDegree ≠ 0 := by
      rw [coeff_natDegree]
      exact leadingCoeff_ne_zero.mpr hp
    have hz (k : ℕ) (hk : p.natDegree < k) : p.coeff k = 0 :=
      coeff_eq_zero_of_natDegree_lt hk
    have hxd (n : ℕ) : (X * derivative p).coeff n = p.coeff n * (n : ℝ) := by
      cases n with
      | zero => simp
      | succ n => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ]
    have hh := congrArg (fun q : ℝ[X] => q.coeff p.natDegree) he
    change (L p).coeff p.natDegree = (C μ * p).coeff p.natDegree at hh
    simp only [L, coeff_add, coeff_sub, mul_assoc, coeff_C_mul, hxd,
      coeff_derivative] at hh
    rw [hz _ (by omega)] at hh
    simp only [zero_mul, zero_sub] at hh
    apply mul_right_cancel₀ hc
    linear_combination -hh
