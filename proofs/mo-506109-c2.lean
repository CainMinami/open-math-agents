import OMAStatements.S_mo_506109_c2

theorem OMA.solution : type_of% @OMA.S_mo_506109_c2.main := by
  intro P a ha
  constructor
  · intro h x hx
    have hxpos : 0 < x := lt_of_lt_of_le (by positivity : 0 < a ^ 2) hx
    have hs : a ≤ Real.sqrt x := by
      rw [← Real.sqrt_sq ha.le]
      exact Real.sqrt_le_sqrt hx
    obtain ⟨hd, he⟩ := h (Real.sqrt x) hs
    rw [Real.sq_sqrt hxpos.le] at hd he
    have eq : deriv P x = -P x * P (Real.sqrt x) / (2 * x) := by
      apply (eq_div_iff (by positivity : (2 : ℝ) * x ≠ 0)).2
      linear_combination -he
    rw [← eq]
    exact hd.hasDerivAt
  · intro h u hu
    have hu' : 0 < u := ha.trans_le hu
    have hd := h (u ^ 2) (pow_le_pow_left₀ ha.le hu 2)
    rw [Real.sqrt_sq hu'.le] at hd
    refine ⟨hd.differentiableAt, ?_⟩
    have he := (eq_div_iff (by positivity : (2 : ℝ) * u ^ 2 ≠ 0)).1 hd.deriv
    linear_combination -he
