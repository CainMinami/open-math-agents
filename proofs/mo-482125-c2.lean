import OMAStatements.S_mo_482125_c2

open MeasureTheory Filter Set Topology

private lemma laplace_diff (f : ℝ → ℝ)
    (hf : IntegrableOn f (Ioi 0)) (hm : IntegrableOn (fun t => t * f t) (Ioi 0))
    (x : ℝ) (hx : 0 < x) :
    IntegrableOn (fun t => Real.exp (-x * t) * (t * f t)) (Ioi 0) ∧
    deriv (fun y : ℝ => ∫ t in Ioi 0, Real.exp (-y * t) * f t) x =
      -(∫ t in Ioi 0, Real.exp (-x * t) * (t * f t)) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  change Integrable f μ at hf
  change Integrable (fun t => t * f t) μ at hm
  have he (y : ℝ) : AEStronglyMeasurable (fun t : ℝ => Real.exp (-y * t)) μ :=
    (by fun_prop : Continuous (fun t : ℝ => Real.exp (-y * t))).aestronglyMeasurable
  have hb (t y : ℝ) (ht : 0 < t) (hy : 0 < y) (a : ℝ) :
      ‖Real.exp (-y * t) * a‖ ≤ ‖a‖ := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hy.le) ht.le))
  have hpos : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
  obtain ⟨hi, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := fun y t : ℝ => Real.exp (-y * t) * f t)
    (F' := fun y t : ℝ => -(Real.exp (-y * t) * (t * f t)))
    (Ioi_mem_nhds hx)
    (Eventually.of_forall fun y => (he y).mul hf.aestronglyMeasurable)
    (hf.norm.mono' ((he x).mul hf.aestronglyMeasurable)
      (hpos.mono fun t ht => hb t x ht hx _))
    ((he x).mul hm.aestronglyMeasurable).neg
    (by
      filter_upwards [hpos] with t ht
      intro y hy
      rw [norm_neg]
      exact hb t y ht hy _) hm.norm
    (by
      refine Eventually.of_forall fun t y _ => ?_
      convert (((hasDerivAt_id' y).neg.mul_const t).exp.mul_const (f t)) using 1 <;> first | rfl | (simp only [Pi.neg_apply]; ring))
  exact ⟨hi.neg.congr (Eventually.of_forall fun t => neg_neg _),
    hd.deriv.trans (integral_neg _)⟩


private lemma moment_limit {μ : Measure ℝ} {G : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {a : ℝ}
    (hi : ∀ n, Integrable (G n) μ)
    (hb : ∀ n, ∀ᵐ t ∂μ, 0 ≤ G n t ∧ G n t ≤ g t)
    (hp : ∀ᵐ t ∂μ, Tendsto (fun n => G n t) atTop (𝓝 (g t)))
    (ha : Tendsto (fun n => ∫ t, G n t ∂μ) atTop (𝓝 a)) :
    Integrable g μ ∧ (∫ t, g t ∂μ) = a := by
  have hm := fun n => (hi n).aestronglyMeasurable
  have hg : Integrable g μ := by
    apply integrable_of_tendsto hp hm
    have he : Tendsto (fun n => ∫⁻ t, ‖G n t‖ₑ ∂μ) atTop (𝓝 (ENNReal.ofReal a)) := by
      apply (ENNReal.tendsto_ofReal ha).congr'
      refine Eventually.of_forall fun n => ?_
      dsimp only
      rw [← ofReal_integral_norm_eq_lintegral_enorm (hi n)]
      exact congrArg ENNReal.ofReal (integral_congr_ae ((hb n).mono fun t ht =>
        (Real.norm_of_nonneg ht.1).symm))
    rw [he.liminf_eq]
    exact ENNReal.ofReal_ne_top
  refine ⟨hg, tendsto_nhds_unique ?_ ha⟩
  apply tendsto_integral_of_dominated_convergence g hm hg _ hp
  intro n
  filter_upwards [hb n] with t ht
  rw [Real.norm_of_nonneg ht.1]
  exact ht.2


set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_482125_c2.main := by
  intro c hc f hn hf hmass hm hmean L hzero hd hode
  let μ := volume.restrict (Ioi (0 : ℝ))
  let x := fun n : ℕ => (1 / 2 : ℝ) ^ n
  have hx (n : ℕ) : 0 < x n := by unfold x; positivity
  have hlim : Tendsto x atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hs : Tendsto (fun n => slope L 0 (x n)) atTop (𝓝 (-1)) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp hd).comp
      (tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun n =>
        ⟨(hx n).le, (hx n).ne'⟩⟩)
  let G := fun (n : ℕ) (t : ℝ) =>
    (t * f t - Real.exp (-x n * t) * (t * f t)) / x n
  have hi (n : ℕ) : Integrable (G n) μ :=
    (Integrable.sub hm (laplace_diff f hf hm _ (hx n)).1).div_const _
  have ha : Tendsto (fun n => ∫ t, G n t ∂μ) atTop (𝓝 (1 + 1 / c)) := by
    have h := hs.neg.add ((hs.pow 2).div_const c)
    norm_num at h
    rw [one_div]
    apply h.congr
    intro n
    obtain ⟨hi', hd'⟩ := laplace_diff f hf hm _ (hx n)
    change deriv L (x n) = _ at hd'
    have ho := hode _ (hx n)
    rw [hd'] at ho
    dsimp only [G, μ]
    rw [integral_div, integral_sub hm hi', hmean, slope_def_field, hzero, sub_zero]
    have hn' := hx n
    generalize (∫ t in Ioi (0 : ℝ), Real.exp (-x n * t) * (t * f t)) = z at ho ⊢
    field_simp
    linarith only [ho]

  have hb (n : ℕ) : ∀ᵐ t ∂μ, 0 ≤ G n t ∧ G n t ≤ t ^ 2 * f t := by
    have ht : ∀ᵐ t ∂μ, 0 < t := ae_restrict_mem measurableSet_Ioi
    filter_upwards [ht, hn] with t ht' hf'
    have hp := mul_nonneg ht'.le hf'
    have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (hx n).le) ht'.le)
    constructor
    · exact div_nonneg (sub_nonneg.mpr (mul_le_of_le_one_left hp he)) (hx n).le
    · apply (div_le_iff₀ (hx n)).mpr
      linarith only [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x n * t)) hp]
  have hp : ∀ᵐ t ∂μ, Tendsto (fun n => G n t) atTop (𝓝 (t ^ 2 * f t)) := by
    refine Eventually.of_forall fun t => ?_
    have he : HasDerivAt (fun y : ℝ => Real.exp (-y * t)) (-t) 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).neg.mul_const t).exp
    have hne : Tendsto x atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall fun n => (hx n).ne'⟩
    have h := (he.tendsto_slope.comp hne).neg.mul_const (t * f t)
    rw [show t ^ 2 * f t = - -t * (t * f t) by ring]
    apply h.congr
    intro n
    simp only [Function.comp_apply, slope_def_field, neg_zero, zero_mul, Real.exp_zero,
      sub_zero, G]
    ring
  obtain ⟨h2, hv⟩ := moment_limit hi hb hp ha
  refine ⟨h2, ?_⟩
  change (∫ t, (t - 1) ^ 2 * f t ∂μ) = _
  change Integrable (fun t => t * f t) μ at hm
  simp_rw [show ∀ t : ℝ, (t - 1) ^ 2 * f t = t ^ 2 * f t - 2 * (t * f t) + f t
    from fun t => by ring]
  have hdif : Integrable (fun t => t ^ 2 * f t - 2 * (t * f t)) μ :=
    h2.sub (hm.const_mul 2)
  rw [integral_add hdif hf, integral_sub h2 (hm.const_mul 2),
    integral_const_mul, hv]
  dsimp only [μ]
  rw [hmean, hmass]
  ring
