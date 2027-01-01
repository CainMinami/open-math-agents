import OMAStatements.S_mo_392907_c2

open MeasureTheory Real OMA.S_mo_392907_c2
open scoped FourierTransform SchwartzMap ENNReal NNReal
noncomputable section

private theorem of_increments {f : ℝ → ℂ} (hf : MemLp f ⊤ volume)
    (K : ℝ) (hK : ∀ x t : ℝ, ‖f (x + t) - f x‖ ≤ K * |t|) : Zygmund f := by
  refine ⟨hf, 2 * K, fun x h => ?_⟩
  rw [show f (x - h) + f (x + h) - 2 * f x =
    (f (x - h) - f x) + (f (x + h) - f x) by ring]
  apply (norm_add_le _ _).trans
  have hm := hK x (-h)
  rw [← sub_eq_add_neg, abs_neg] at hm
  linarith [hK x h]

/-- The second implication holds even without the bound on projections. -/
theorem OMA.schwartz_zygmund (f : 𝓢(ℝ, ℂ)) : Zygmund f := by
  let K : ℝ≥0 := ⟨SchwartzMap.seminorm ℝ 0 1 f, apply_nonneg _ _⟩
  have hL : LipschitzWith K f := by
    refine lipschitzWith_of_nnnorm_deriv_le f.differentiable fun x => ?_
    change ‖deriv (⇑f) x‖ ≤ SchwartzMap.seminorm ℝ 0 1 f
    simpa using SchwartzMap.le_seminorm' ℝ 0 1 f x
  refine of_increments (f.memLp_top volume) K fun x t => ?_
  simpa [Real.norm_eq_abs] using hL.norm_sub_le (x + t) x

private def wave (x : ℝ) := Complex.exp (↑(2 * π * x) * Complex.I)

private lemma wave_norm (x : ℝ) : ‖wave x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

private lemma wave_add (x t : ℝ) : wave (x + t) = wave x * wave t := by
  simp only [wave, mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

private lemma wave_Z : Zygmund wave := by
  have hm : MemLp wave ⊤ volume := by
    have hc : Continuous wave := by unfold wave; fun_prop
    exact memLp_top_of_bound hc.aestronglyMeasurable 1
      (ae_of_all _ fun x => (wave_norm x).le)
  refine of_increments hm (2 * π) fun x t => ?_
  rw [wave_add, ← mul_sub_one, norm_mul, wave_norm, one_mul]
  unfold wave
  rw [mul_comm _ Complex.I]
  simpa [Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos] using
    (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * π * t))

private lemma unit_band : band 0 1 = 1 := by
  have ha : cutoff (0 + 1) 1 = 1 := by
    apply ContDiffBump.one_of_mem_closedBall
    norm_num [Metric.mem_closedBall, cutoff]
  have hb : cutoff 0 1 = 0 := by
    apply ContDiffBump.zero_of_le_dist
    norm_num [cutoff]
  change ((cutoff (0 + 1) 1 : ℝ) : ℂ) - ((cutoff 0 1 : ℝ) : ℂ) = 1
  rw [ha, hb, Complex.ofReal_one, Complex.ofReal_zero, sub_zero]

private lemma wave_proj : proj 0 wave = wave := by
  let g : 𝓢(ℝ, ℂ) := 𝓕⁻ (band 0)
  have hg : 𝓕 (⇑g) 1 = 1 := by
    rw [← SchwartzMap.fourier_coe, show 𝓕 g = band 0 from
      FourierTransform.fourier_fourierInv_eq (band 0)]
    exact unit_band
  funext x
  calc
    proj 0 wave x = 𝓕 (⇑g) 1 * wave x := by
      rw [Real.fourier_real_eq_integral_exp_smul, ← integral_mul_const]
      apply integral_congr_ae
      filter_upwards with y
      change g y * wave (x - y) = _ * wave x
      rw [sub_eq_add_neg, wave_add, smul_eq_mul]
      unfold wave
      rw [show -2 * π * y * 1 = 2 * π * (-y) by ring]
      ring
    _ = wave x := by rw [hg, one_mul]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_392907_c2.main) := by
  intro h
  obtain ⟨_, hb⟩ := h.1 wave wave_Z
  have hm := (hb 0 (by simp)).1
  rw [wave_proj] at hm
  have hc := hm.norm
  simp only [wave_norm] at hc
  rw [memLp_const_iff (by norm_num) (by norm_num)] at hc
  simp [Real.volume_univ] at hc
