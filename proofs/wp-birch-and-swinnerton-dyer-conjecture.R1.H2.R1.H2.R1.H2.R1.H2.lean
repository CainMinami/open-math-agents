import OMAReductions.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H2_R1_H2_R1_H2_R1

open Complex Filter MeasureTheory Set
open scoped Topology

/-- Cauchy–Goursat with the common strip majorant on all four sides. The
vertical integrability estimate follows the parent reduction by @vcheckk. -/
private lemma shift_lines {F : ℂ → ℂ} (hF : Differentiable ℂ F) (a b K : ℝ)
    (hK : ∀ x ∈ uIcc a b, ∀ y : ℝ,
      ‖F (x + y * I)‖ ≤ K / (1 + y ^ 2)) :
    (∫ y : ℝ, F (a + y * I)) = ∫ y : ℝ, F (b + y * I) := by
  let V := fun x T : ℝ => ∫ y : ℝ in -T..T, F (x + y * I)
  let H := fun y : ℝ => ∫ x : ℝ in a..b, F (x + y * I)
  have hV (x : ℝ) (hx : x ∈ uIcc a b) :
      Tendsto (V x) atTop (𝓝 (∫ y : ℝ, F (x + y * I))) := by
    have hi : Integrable (fun y : ℝ => F (x + y * I)) := by
      refine (integrable_inv_one_add_sq.const_mul K).mono' ?_ ?_
      · exact (hF.continuous.comp (continuous_const.add
          (Complex.continuous_ofReal.mul continuous_const))).aestronglyMeasurable
      · exact ae_of_all _ fun y => by simpa only [div_eq_mul_inv] using hK x hx y
    exact intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  have hH (g : ℝ → ℝ) (hg : Tendsto (fun T => g T ^ 2) atTop atTop) :
      Tendsto (fun T => H (g T)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun T => K / (1 + g T ^ 2) * |b - a|) atTop (𝓝 0) := by
      simpa only [zero_mul] using
        ((tendsto_const_nhds (x := K)).div_atTop
          (tendsto_atTop_add_const_left _ 1 hg)).mul_const |b - a|
    refine squeeze_zero_norm (fun T => ?_) hlim
    exact intervalIntegral.norm_integral_le_of_norm_le_const fun x hx =>
      hK x (Ioc_subset_Icc_self hx) (g T)
  have hp : Tendsto (fun T : ℝ => T ^ 2) atTop atTop := tendsto_pow_atTop two_ne_zero
  have htop := hH (fun T => T) hp
  have hbot := hH (fun T => -T) (by simpa only [neg_sq] using hp)
  have heq (T : ℝ) : H (-T) - H T + I * V b T - I * V a T = 0 := by
    have h := Complex.integral_boundary_rect_eq_zero_of_differentiableOn F
      (a + (-T : ℝ) * I) (b + T * I) hF.differentiableOn
    simpa only [add_re, add_im, ofReal_re, ofReal_im, mul_re, mul_im, I_re, I_im,
      mul_zero, mul_one, zero_mul, sub_zero, zero_add, add_zero, smul_eq_mul, H, V] using h
  have hlim := (((hbot.sub htop).add ((hV b right_mem_uIcc).const_mul I)).sub
    ((hV a left_mem_uIcc).const_mul I))
  have hzero := tendsto_nhds_unique hlim
    (tendsto_const_nhds.congr' (Eventually.of_forall fun T => (heq T).symm))
  rw [sub_zero, zero_add, sub_eq_zero] at hzero
  exact (mul_left_cancel₀ I_ne_zero hzero).symm

theorem OMA.solution : OMA.R_wp_birch_and_swinnerton_dyer_conjecture_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro Λ hΛ hdecay a b t ht
  let F := fun z : ℂ => (t : ℂ) ^ (-z) * Λ z
  have hF : Differentiable ℂ F :=
    (differentiable_id.neg.const_cpow (.inl (Complex.ofReal_ne_zero.mpr ht.ne'))).mul hΛ
  obtain ⟨C, hC⟩ := hdecay (min a b) (max a b)
  have hc : Continuous (fun x : ℝ => t ^ (-x)) :=
    continuous_const.rpow (continuous_id.neg) fun _ => Or.inl ht.ne'
  obtain ⟨B, hB⟩ := isCompact_uIcc.exists_bound_of_continuousOn hc.continuousOn
  unfold mellinInv
  congr 1
  refine shift_lines hF a b (B * max C 0) ?_
  intro x hx y
  have hΛxy : ‖Λ (x + y * I)‖ ≤ C / (1 + y ^ 2) := by
    simpa using hC (x + y * I) (by simpa using hx.1) (by simpa using hx.2)
  have htx : t ^ (-x) ≤ B := by
    simpa only [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht _)] using hB x hx
  have hB0 := (Real.rpow_pos_of_pos ht (-x)).le.trans htx
  dsimp only [F]
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, mul_div_assoc]
  simp only [neg_re, add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul,
    sub_zero, add_zero]
  exact mul_le_mul htx (hΛxy.trans (div_le_div_of_nonneg_right (le_max_left C 0)
    (by positivity))) (norm_nonneg _) hB0
