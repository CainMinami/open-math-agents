import OMAStatements.S_mo_85023_c2

open OMA.S_mo_85023_c2

theorem OMA.solution : type_of% @OMA.S_mo_85023_c2.main := by
  intro n b x _ hb
  obtain ⟨t, ht, hmin⟩ := Real.exists_isMinOn_Gamma_Ioi
  have ht0 : 0 < t := lt_trans zero_lt_one ht.1
  have hEq : gammaMin = Real.Gamma t := by
    apply IsLeast.csInf_eq
    exact ⟨⟨t, ht0, rfl⟩, by
      rintro _ ⟨y, hy, rfl⟩
      exact hmin hy⟩
  rw [hEq, add_comm (1 : ℝ), add_pow, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  rw [one_pow, mul_one, mul_comm (Real.Gamma b / Real.Gamma t)]
  have hx : (-x) ^ k ≤ |x| ^ k := by
    simpa only [abs_pow, abs_neg] using le_abs_self ((-x) ^ k)
  have hk : 0 < b + (k : ℝ) := by positivity
  exact mul_le_mul
    (mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _))
    (div_le_div_of_nonneg_left (Real.Gamma_pos_of_pos hb).le
      (Real.Gamma_pos_of_pos ht0) (hmin hk))
    (div_nonneg (Real.Gamma_pos_of_pos hb).le (Real.Gamma_pos_of_pos hk).le)
    (by positivity)
