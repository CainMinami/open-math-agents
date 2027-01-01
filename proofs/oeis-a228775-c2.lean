import OMAStatements.S_oeis_a228775_c2

open OMA.S_oeis_a228775_c2

private theorem twelve : IsGreatest (lengths 12) 43 := by
  constructor
  · refine ⟨by decide, ?_⟩
    intro j hj hk
    interval_cases j
    · exact ⟨13, by norm_num⟩
    · exact ⟨29, by norm_num⟩
    · exact ⟨37, by norm_num⟩
    · exact ⟨53, by norm_num⟩
    · exact ⟨61, by norm_num⟩
    · exact ⟨73, by norm_num⟩
    · exact ⟨89, by norm_num⟩
    · exact ⟨97, by norm_num⟩
    · exact ⟨109, by norm_num⟩
    · exact ⟨127, by norm_num⟩
    · exact ⟨137, by norm_num⟩
    · exact ⟨149, by norm_num⟩
    · exact ⟨157, by norm_num⟩
    · exact ⟨173, by norm_num⟩
    · exact ⟨181, by norm_num⟩
    · exact ⟨193, by norm_num⟩
    · exact ⟨211, by norm_num⟩
    · exact ⟨223, by norm_num⟩
    · exact ⟨229, by norm_num⟩
    · exact ⟨241, by norm_num⟩
    · exact ⟨257, by norm_num⟩
    · exact ⟨269, by norm_num⟩
    · exact ⟨277, by norm_num⟩
    · exact ⟨293, by norm_num⟩
    · exact ⟨307, by norm_num⟩
    · exact ⟨313, by norm_num⟩
    · exact ⟨331, by norm_num⟩
    · exact ⟨337, by norm_num⟩
    · exact ⟨349, by norm_num⟩
    · exact ⟨367, by norm_num⟩
    · exact ⟨373, by norm_num⟩
    · exact ⟨389, by norm_num⟩
    · exact ⟨397, by norm_num⟩
    · exact ⟨409, by norm_num⟩
    · exact ⟨421, by norm_num⟩
    · exact ⟨433, by norm_num⟩
    · exact ⟨449, by norm_num⟩
    · exact ⟨457, by norm_num⟩
    · exact ⟨479, by norm_num⟩
    · exact ⟨487, by norm_num⟩
    · exact ⟨499, by norm_num⟩
    · exact ⟨509, by norm_num⟩
    · exact ⟨521, by norm_num⟩
  · intro k hk
    by_contra! h
    obtain ⟨p, hp, hl, hr⟩ := hk.2 44 (by decide) (by omega)
    norm_num at hl hr
    interval_cases p <;> norm_num at hp

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a228775_c2.main) := by
  intro h
  obtain ⟨k, hk, hb⟩ := h 12 (by decide)
  have he := hk.unique twelve
  subst k
  norm_num at hb
  have hlog : Real.log 516 < 6 + 1 / 2 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).2
    rw [Real.exp_add, show (6 : ℝ) = ↑(6 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
    have ha : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hc := Real.add_one_le_exp (1 / 2)
    calc
      (516 : ℝ) < 2.7 ^ 6 * (1 / 2 + 1) := by norm_num
      _ ≤ _ := by gcongr
  nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 516 by norm_num)]
