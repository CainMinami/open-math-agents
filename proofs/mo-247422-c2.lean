import OMAStatements.S_mo_247422_c2

open Real Filter Topology MeasureTheory Set OMA.S_mo_247422_c2

private lemma line_lb {x : ℝ} (hx : 0 < x) : 0.39 * x < line x := by
  have he : 1.64 < exp eulerMascheroniConstant := by
    have h := exp_lt_exp.mpr one_half_lt_eulerMascheroniConstant
    have hh : exp (1 / 2) * exp (1 / 2) = exp 1 := by
      rw [← exp_add]; norm_num
    nlinarith [exp_one_gt_d9, exp_pos (1 / 2)]
  have hd : exp (-eulerMascheroniConstant) < 0.61 := by
    rw [exp_neg, inv_eq_one_div, div_lt_iff₀ (exp_pos _)]
    linarith
  unfold line
  nlinarith [exp_pos (-eulerMascheroniConstant)]

private lemma bound (x : ℝ) (hx : 0 < x) :
    Gamma (x + 1) / line x ^ x ≤ 100 * exp (-x / 100) := by
  have hl : 0 < line x := lt_trans (by positivity) (line_lb hx)
  have he : 2.68 < exp 0.99 := by
    rw [show (0.99 : ℝ) = 1 + (-0.01) by norm_num, exp_add]
    nlinarith [exp_one_gt_d9, add_one_le_exp (-0.01)]
  have hc : x ≤ 0.99 * (line x * exp 0.99) := by
    nlinarith [line_lb hx]
  let C := line x ^ x * exp (-x / 100)
  rw [div_le_iff₀ (rpow_pos_of_pos hl _), Gamma_eq_integral (by positivity : 0 < x + 1),
    add_sub_cancel_right]
  have ha : (-0.01 : ℝ) < 0 := by norm_num
  have hi := Real.GammaIntegral_convergent (show 0 < x + 1 by positivity)
  rw [add_sub_cancel_right] at hi
  calc
    _ ≤ ∫ t : ℝ in Ioi 0, C * exp (-0.01 * t) := by
      apply setIntegral_mono_on hi ((integrableOn_exp_mul_Ioi ha 0).const_mul C) measurableSet_Ioi
      intro t ht
      change 0 < t at ht
      have hd : t / (line x * exp 0.99) ≤ 0.99 * t / x := by
        rw [div_le_div_iff₀ (by positivity) hx]
        nlinarith [mul_le_mul_of_nonneg_left hc ht.le]
      have h := log_le_sub_one_of_pos (show 0 < t / (line x * exp 0.99) by positivity)
      rw [log_div ht.ne' (by positivity), log_mul hl.ne' (by positivity), log_exp] at h
      have hh := mul_le_mul_of_nonneg_right (h.trans (sub_le_sub_right hd 1)) hx.le
      rw [sub_mul, sub_mul, div_mul_cancel₀ _ hx.ne'] at hh
      dsimp [C]
      rw [rpow_def_of_pos ht, rpow_def_of_pos hl, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
      linarith
    _ = _ := by
      rw [integral_const_mul, integral_exp_mul_Ioi ha, mul_zero, exp_zero]
      unfold C
      ring

theorem OMA.solution : type_of% @OMA.S_mo_247422_c2.main := by
  refine ⟨?_, ?_, bound, ?_⟩
  · have h := (Real.hasDerivAt_Gamma_one.log (by simp)).tendsto_slope_zero_right
    simp only [Gamma_one, log_one, sub_zero, div_one, smul_eq_mul] at h
    simp only [line, mul_zero, zero_add]
    apply ((Real.continuous_exp.tendsto _).comp h).congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    change 0 < x at hx
    simp only [Function.comp_apply]
    rw [rpow_def_of_pos (Gamma_pos_of_pos (by positivity)), one_div, add_comm x, mul_comm]
  · simp [line, Gamma_add_one]
  · have ht : Tendsto (fun x : ℝ => -x / 100) atTop atBot := by
      simpa only [neg_div, Function.comp_def, id_eq] using
        tendsto_neg_atTop_atBot.comp (tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 100))
    have hu := (tendsto_exp_atBot.comp ht).const_mul (100 : ℝ)
    rw [mul_zero] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      exact div_nonneg (Gamma_pos_of_pos (by positivity)).le
        (rpow_nonneg (le_trans (by positivity) (line_lb hx).le) _)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx using bound x hx
