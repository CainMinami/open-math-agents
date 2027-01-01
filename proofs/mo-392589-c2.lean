import OMAStatements.S_mo_392589_c2

open MeasureTheory Real Set OMA.S_mo_392589_c2

private theorem evalIntegral :
    (∫ x in (0 : ℝ)..1, log x / √(1 + x ^ 4)) = -E₄ [some 0] 1 := by
  let μ := volume.restrict (Ioc (0 : ℝ) 1)
  let g : ℝ → ℝ := fun x => 1 / √(1 + x ^ 4)
  have cg : Continuous g := continuous_const.div
    (by fun_prop) (fun x => by positivity)
  let F : ℝ → ℝ → ℝ := fun x t => if x < t then g x * t⁻¹ else 0
  have row (x : ℝ) (hx : x ∈ Ioc (0 : ℝ) 1) :
      Integrable (F x) μ ∧ (∫ t, F x t ∂μ) = -(log x * g x) := by
    have hs : Ioi x ∩ Ioc (0 : ℝ) 1 = Ioc x 1 := by
      ext t
      simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
      exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,hx.1.trans h.1,h.2⟩⟩
    have he : F x = (Ioi x).indicator (fun t => g x * t⁻¹) := by
      ext t
      simp [F, indicator]
    have hn : (0 : ℝ) ∉ uIcc x 1 := by
      rw [uIcc_of_le hx.2]
      exact fun h => hx.1.not_ge h.1
    rw [he, integrable_indicator_iff measurableSet_Ioi, integral_indicator measurableSet_Ioi]
    unfold IntegrableOn μ
    rw [Measure.restrict_restrict measurableSet_Ioi, hs]
    constructor
    · exact (ContinuousOn.integrableOn_Icc (f := fun t : ℝ => g x * t⁻¹)
        (a := x) (b := 1) (continuousOn_const.mul (continuousOn_id.inv₀
          (fun t ht => (hx.1.trans_le ht.1).ne')))).mono_set Ioc_subset_Icc_self
    · rw [integral_const_mul, ← intervalIntegral.integral_of_le hx.2, integral_inv hn,
        one_div, log_inv]
      ring
  have hi : Integrable (Function.uncurry F) (μ.prod μ) := by
    have hm : Measurable (Function.uncurry F) := by
      unfold Function.uncurry F
      exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
        ((cg.measurable.comp measurable_fst).mul measurable_snd.inv) measurable_const
    apply (integrable_prod_iff hm.aestronglyMeasurable).2
    constructor
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
      exact (row x hx).1
    · have hl : IntervalIntegrable log volume 0 1 := intervalIntegral.intervalIntegrable_log'
      apply (hl.mul_continuousOn cg.continuousOn).neg.1.congr
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
      change -(log x * g x) = ∫ t, ‖F x t‖ ∂μ
      rw [← (row x hx).2]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      have ht0 : 0 < t := ht.1
      exact (Real.norm_of_nonneg (show 0 ≤ F x t by unfold F g; split <;> positivity)).symm
  have col (t : ℝ) (ht : t ∈ Ioc (0 : ℝ) 1) :
      (∫ x, F x t ∂μ) = E₄ [] t / (t - 0) := by
    have hs : Iio t ∩ Ioc (0 : ℝ) 1 = Ioo 0 t := by
      ext x
      simp only [mem_inter_iff, mem_Iio, mem_Ioc, mem_Ioo]
      exact ⟨fun h => ⟨h.2.1,h.1⟩, fun h => ⟨h.2,h.1,h.2.le.trans ht.2⟩⟩
    have he : (fun x => F x t) = (Iio t).indicator (fun x => g x * t⁻¹) := by
      ext x
      simp [F, indicator]
    rw [he, integral_indicator measurableSet_Iio, show μ = volume.restrict (Ioc (0 : ℝ) 1) from rfl,
        Measure.restrict_restrict measurableSet_Iio, hs, ← integral_Ioc_eq_integral_Ioo,
        integral_mul_const, E₄, intervalIntegral.integral_of_le ht.1.le, sub_zero, div_eq_mul_inv]
  rw [E₄, intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
  rw [← neg_eq_iff_eq_neg]
  rw [← integral_neg]
  calc
    _ = ∫ x, ∫ t, F x t ∂μ ∂μ := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with x hx
      simp [row x hx, g, div_eq_mul_inv]
    _ = _ := (integral_integral_swap hi).trans (integral_congr_ae (by
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with t ht
      exact col t ht))

private theorem eliSum (x q : ℂ) (hq : ‖q‖ < 1) (hx : ‖x * q‖ ≤ 1) :
    HasSum (fun j : ℕ => -(x * q) ^ (j+1) / (1 + q ^ (j+1)) / (j+1 : ℂ)^2)
      (ELi 2 0 x (-1) q) := by
  let z : ℕ → ℂ := fun j => -(x * q) ^ (j+1) / (1 + q ^ (j+1)) / (j+1 : ℂ)^2
  have hp (j : ℕ) : ‖q ^ (j+1)‖ ≤ ‖q‖ := by
    rw [norm_pow, pow_succ]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hq.le)
  have hz : Summable z := by
    have hs : Summable (fun j : ℕ => 1 / (j+1 : ℝ)^2) := by
      simpa using (summable_nat_add_iff 1).2 (summable_one_div_nat_pow.mpr (by decide : 1 < 2))
    apply Summable.of_norm_bounded (hs.mul_left (1 / (1 - ‖q‖)))
    intro j
    have hd : 1 - ‖q‖ ≤ ‖1 + q ^ (j+1)‖ := by
      have h := norm_sub_norm_le (1 : ℂ) (-q ^ (j+1))
      rw [norm_one, norm_neg, sub_neg_eq_add] at h
      linarith [hp j]
    have hn : ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 := by
      simpa using Complex.norm_natCast (j+1)
    simp only [z, norm_div, norm_neg, norm_pow, hn]
    rw [← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (div_le_div₀ zero_le_one
      (pow_le_one₀ (norm_nonneg _) hx) (sub_pos.mpr hq) hd) (sq_nonneg _)
  suffices ELi 2 0 x (-1) q = ∑' j, z j by rw [this]; exact hz.hasSum
  unfold ELi
  apply tsum_congr
  intro j
  let u := -q ^ (j+1)
  have hu : ‖u‖ < 1 := by simpa [u] using (hp j).trans_lt hq
  let A := x ^ (j+1) / (j+1 : ℂ)^2
  have eq : z j = A * u * (1 - u)⁻¹ := by
    unfold z A u
    rw [mul_pow]
    ring
  rw [eq]
  apply HasSum.tsum_eq
  apply ((hasSum_geometric_of_norm_lt_one hu).mul_left (A * u)).congr_fun
  intro k
  simp only [A, u, pow_zero, div_one, pow_mul, show -q ^ (j+1) = (-1 : ℂ) * q ^ (j+1) by ring]
  simp only [mul_pow, pow_succ (-1 : ℂ) k, pow_succ (q ^ (j+1)) k]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_392589_c2.main := by
  refine ⟨evalIntegral, ?_⟩
  intro q θ hq hpos hneg
  apply (((eliSum _ _ hq hneg).sub (eliSum _ _ hq hpos)).div_const (2 * Complex.I)).congr_fun
  intro j
  rw [mul_pow, mul_pow, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      Complex.sin, mul_neg]
  push_cast
  simp only [div_eq_mul_inv, mul_inv_rev, Complex.inv_I]
  ring
