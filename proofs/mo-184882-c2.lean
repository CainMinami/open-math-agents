import OMAStatements.S_mo_184882_c2

open MeasureTheory Set OMA.S_mo_184882_c2
open scoped ENNReal

namespace ParabolicEstimate

variable {μ : Measure ℝ}

private lemma mass (f : Lp ℂ 2 μ) :
    (∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) ∂μ) = ENNReal.ofReal (‖f‖ ^ 2) := by
  have hi := (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun y => sq_nonneg _)]
  have h := L2.inner_def (𝕜 := ℝ) f f
  simp only [real_inner_self_eq_norm_sq] at h
  exact congrArg ENNReal.ofReal h.symm

private noncomputable def kernel (ε k t : ℝ) := k * Real.exp (-(2 * ε * k) * t)

private lemma kernel_pos {ε k t : ℝ} (hk : 0 < k) : 0 ≤ kernel ε k t := by
  unfold kernel
  positivity

private lemma kernel_integral {ε k : ℝ} (he : 0 < ε) (hk : 0 < k) :
    (∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (kernel ε k t)) =
      ENNReal.ofReal (1 / (2 * ε)) := by
  have ha : -(2 * ε * k) < 0 := by exact neg_neg_of_pos (by positivity)
  have hi : IntegrableOn (kernel ε k) (Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi ha 0).const_mul k
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall fun _ => kernel_pos hk)]
  unfold kernel
  rw [integral_const_mul, integral_exp_mul_Ioi ha, mul_zero, Real.exp_zero]
  congr 1
  field_simp

/-- 齐次项先对时间积分，再对谱变量积分。 -/
private lemma initial_finite [SigmaFinite μ] (f : Lp ℂ 2 μ)
    (k : ℝ → ℝ) (hm : Measurable k) (hk : ∀ y, 1 ≤ k y)
    {ε A : ℝ} (he : 0 < ε) (hA : 0 ≤ A) :
    (∫⁻ t in Ioc (0 : ℝ) 1, ∫⁻ y, ENNReal.ofReal (kernel ε (k y) t) *
      ENNReal.ofReal (A * ‖f y‖ ^ 2) ∂μ) < ∞ := by
  refine lt_of_le_of_lt (lintegral_mono_set Ioc_subset_Ioi_self) ?_
  have hf := (Lp.stronglyMeasurable f).measurable
  rw [lintegral_lintegral_swap]
  · simp_rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,
      fun y => kernel_integral he (lt_of_lt_of_le zero_lt_one (hk y)),
      ENNReal.ofReal_mul hA]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mass]
    finiteness
  · apply Measurable.aemeasurable
    unfold Function.uncurry kernel
    fun_prop

private lemma kernel_le {ε k t : ℝ} (he : 0 < ε) (ht : 0 < t) :
    kernel ε k t ≤ 1 / (2 * ε * t) := by
  unfold kernel
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv]
  apply (div_le_div_iff₀ (Real.exp_pos _) (by positivity)).mpr
  rw [one_mul]
  linarith [Real.add_one_le_exp (2 * ε * k * t)]

private noncomputable def factor (M : ℝ) := 2 * Real.exp (2 * (1 + M))

private lemma factor_pos (M : ℝ) : 0 < factor M := by unfold factor; positivity

private lemma scalar_estimate {ε k t M : ℝ} (hM : 0 ≤ M) (hk : 0 < k)
    (he : ε ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1) (z w : ℂ) :
    k * ‖(Real.exp (ε * t * (1 + M - k)) : ℂ) * z‖ ^ 2 ≤
      kernel ε k t * (factor M * ‖w‖ ^ 2) + factor M / (2 * ε * t) * ‖z - w‖ ^ 2 := by
  have hz : ‖z‖ ^ 2 ≤ 2 * (‖w‖ ^ 2 + ‖z - w‖ ^ 2) := by
    have h := norm_le_norm_add_norm_sub w z
    rw [norm_sub_rev] at h
    nlinarith [sq_nonneg (‖w‖ - ‖z - w‖), norm_nonneg z]
  have het : ε * t ≤ 1 := mul_le_one₀ he.2 ht.1.le ht.2
  have hex : Real.exp (ε * t * (1 + M - k)) ^ 2 ≤
      Real.exp (2 * (1 + M)) * Real.exp (-(2 * ε * k) * t) := by
    rw [← Real.exp_add, ← Real.exp_nat_mul, Real.exp_le_exp]
    norm_num
    nlinarith [mul_le_mul_of_nonneg_right het (show 0 ≤ 1 + M by positivity)]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), mul_pow]
  calc
    _ ≤ k * ((Real.exp (2 * (1 + M)) * Real.exp (-(2 * ε * k) * t)) *
        (2 * (‖w‖ ^ 2 + ‖z - w‖ ^ 2))) := by gcongr
    _ = kernel ε k t * (factor M * ‖w‖ ^ 2) +
        factor M * kernel ε k t * ‖z - w‖ ^ 2 := by unfold kernel factor; ring
    _ ≤ _ := by
      rw [div_eq_mul_one_div (factor M)]
      have := factor_pos M
      gcongr
      exact kernel_le he.1 ht.1

variable {n : ℕ} {V₁ : Space n → ℝ} {M : ℝ}

private lemma exp_bound (H : Flow V₁ M μ) (hM : 0 ≤ M) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (y : ℝ) :
    Real.exp (s * (1 + M - H.k y)) ≤ Real.exp M := by
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ s * M := mul_le_mul_of_nonneg_left (by linarith [H.lower y]) hs.1
    _ ≤ _ := mul_le_of_le_one_left hM hs.2

private lemma heat_bound (H : Flow V₁ M μ) (hM : 0 ≤ M) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (f : State n) :
    ‖H.heat s f‖ ≤ Real.exp M * ‖f‖ := by
  rw [← H.U.norm_map (H.heat s f), ← H.U.norm_map f]
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [H.heat_spec s hs.1 f] with y hy
  rw [hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (exp_bound H hM hs y) (norm_nonneg _)

/-- 对固定初值，用支配收敛证明热半群的强连续性。 -/
private lemma heat_strong (H : Flow V₁ M μ) (hM : 0 ≤ M) (f : State n) :
    ContinuousOn (fun s => H.heat s f) (Icc (0 : ℝ) 1) := by
  intro r hr
  let m := fun s y => Real.exp (s * (1 + M - H.k y))
  let G := fun s y => (m s y - m r y) ^ 2 * ‖H.U f y‖ ^ 2
  have hi := (memLp_two_iff_integrable_sq_norm
    (Lp.aestronglyMeasurable (H.U f))).mp (Lp.memLp _)
  have hc : ContinuousOn (fun s => ∫ y, G s y ∂μ) (Icc (0 : ℝ) 1) := by
    refine continuousOn_of_dominated (F := G) ?_ ?_ (hi.const_mul (Real.exp M ^ 2)) ?_
    · intro s _
      have hk := H.measurable_k
      have hf := (Lp.stronglyMeasurable (H.U f)).measurable
      apply Measurable.aestronglyMeasurable
      unfold G m
      fun_prop
    · intro s hs
      apply Filter.Eventually.of_forall
      intro y
      have hb : |m s y - m r y| ≤ Real.exp M := by
        unfold m
        exact abs_le.mpr ⟨by linarith [exp_bound H hM hr y, Real.exp_pos (s * (1 + M - H.k y))],
          by linarith [exp_bound H hM hs y, Real.exp_pos (r * (1 + M - H.k y))]⟩
      unfold G
      rw [Real.norm_of_nonneg (by positivity), ← sq_abs (m s y - m r y)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hb 2) (sq_nonneg _)
    · apply Filter.Eventually.of_forall
      intro y
      unfold G m
      fun_prop
  have hd : ContinuousOn (fun s => ‖H.heat s f - H.heat r f‖) (Icc (0 : ℝ) 1) := by
    apply hc.sqrt.congr
    intro s hs
    let d := H.U (H.heat s f) - H.U (H.heat r f)
    have eq : (∫ y, G s y ∂μ) = ‖d‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [H.heat_spec s hs.1 f, H.heat_spec r hr.1 f,
        Lp.coeFn_sub (H.U (H.heat s f)) (H.U (H.heat r f))] with y hy hz hsub
      unfold d
      rw [real_inner_self_eq_norm_sq, hsub, Pi.sub_apply, hy, hz, ← sub_mul,
        ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    simp only [eq, Real.sqrt_sq (norm_nonneg _)]
    rw [← H.U.norm_map, map_sub]
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [sub_self, norm_zero] using (hd r hr).tendsto

private lemma heat_path (H : Flow V₁ M μ) (hM : 0 ≤ M) {u : ℝ → State n}
    (hu : ContinuousOn u (Icc 0 1)) {ε : ℝ} (he : ε ∈ Ioc (0 : ℝ) 1) :
    ContinuousOn (fun t => H.heat (ε * t) (u t)) (Icc 0 1) := by
  have hmap : MapsTo (fun s => ε * s) (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1) :=
    fun _ hs => ⟨mul_nonneg he.1.le hs.1, mul_le_one₀ he.2 hs.1 hs.2⟩
  intro r hr
  have hc : ContinuousOn (fun s => H.heat (ε * s) (u r)) (Icc (0 : ℝ) 1) :=
    (heat_strong H hM (u r)).comp (continuousOn_const.mul continuousOn_id) hmap
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have ht := ((tendsto_iff_norm_sub_tendsto_zero.mp (hu r hr)).const_mul (Real.exp M)).add
    (tendsto_iff_norm_sub_tendsto_zero.mp (hc r hr))
  rw [mul_zero, add_zero] at ht
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ => norm_nonneg _) ?_ ht
  filter_upwards [self_mem_nhdsWithin] with s hs
  refine (norm_sub_le_norm_sub_add_norm_sub _ (H.heat (ε * s) (u r)) _).trans ?_
  rw [← map_sub]
  exact add_le_add (heat_bound H hM (hmap hs) _) le_rfl

/-- 把谱能量拆成初值项与余项。余项的范数至多为 C t，足以抵消 1/t。 -/
private lemma slice (H : Flow V₁ M μ) {ε t C : ℝ} (hM : 0 ≤ M)
    (he : ε ∈ Ioc (0 : ℝ) 1) (ht : t ∈ Ioc (0 : ℝ) 1)
    (f g : State n) (hd : ‖g - H.wave t f‖ ≤ C * t) :
    h1sq (H.heat (ε * t) g) ≤
      (∫⁻ y, ENNReal.ofReal (kernel ε (H.k y) t) *
        ENNReal.ofReal (factor M * ‖H.U f y‖ ^ 2) ∂μ) +
      ENNReal.ofReal (factor M / (2 * ε) * C ^ 2) := by
  let d := H.U (g - H.wave t f)
  have hm := factor_pos M
  have hε := he.1
  have ht0 := ht.1
  have hB : 0 ≤ factor M / (2 * ε * t) := by positivity
  have hd' : ‖d‖ ≤ C * t := by simpa only [d, LinearIsometryEquiv.norm_map] using hd
  have hbound : factor M / (2 * ε * t) * ‖d‖ ^ 2 ≤ factor M / (2 * ε) * C ^ 2 := by
    calc
      _ ≤ factor M / (2 * ε * t) * (C * t) ^ 2 := by gcongr
      _ = (factor M / (2 * ε) * C ^ 2) * t := by field_simp
      _ ≤ _ := mul_le_of_le_one_right (by positivity) ht.2
  have hdmeas := (Lp.stronglyMeasurable d).measurable
  refine le_trans (le_add_right (le_refl _) : h1sq (H.heat (ε * t) g) ≤
    h1sq (H.heat (ε * t) g) + (∫⁻ x : Space n, ENNReal.ofReal
      ((M - V₁ x) * ‖H.heat (ε * t) g x‖ ^ 2))) ?_
  rw [H.form]
  calc
    _ ≤ ∫⁻ y, ENNReal.ofReal (kernel ε (H.k y) t) *
        ENNReal.ofReal (factor M * ‖H.U f y‖ ^ 2) +
        ENNReal.ofReal (factor M / (2 * ε * t)) * ENNReal.ofReal (‖d y‖ ^ 2) ∂μ := by
      apply lintegral_mono_ae
      have heqd : d = H.U g - H.U (H.wave t f) := map_sub H.U _ _
      filter_upwards [H.heat_spec (ε * t) (by positivity) g, H.wave_spec t f,
        Lp.coeFn_sub (H.U g) (H.U (H.wave t f))] with y hheat hw hsub
      have hk : 0 < H.k y := lt_of_lt_of_le zero_lt_one (H.lower y)
      rw [hheat, heqd, hsub, Pi.sub_apply,
        ← ENNReal.ofReal_mul (kernel_pos hk), ← ENNReal.ofReal_mul hB,
        ← ENNReal.ofReal_add (mul_nonneg (kernel_pos hk) (by positivity)) (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hw' : ‖H.U (H.wave t f) y‖ = ‖H.U f y‖ := by
        rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      rw [← hw']
      exact scalar_estimate hM hk he ht _ _
    _ ≤ _ := by
      rw [lintegral_add_right _ (by fun_prop),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mass,
        ← ENNReal.ofReal_mul hB]
      exact add_le_add le_rfl (ENNReal.ofReal_le_ofReal hbound)

private lemma potential_bound {α β K : ℝ} {V₂ : ℝ → Space n → ℂ}
    (hM : 0 ≤ M) (ha : 0 < α) (hb : 0 < β)
    (hV : ∀ᵐ x, |V₁ x| ≤ M)
    (hG : GaussianBound V₂ α β K ∨ GaussianBound (fun t x => V₁ x + V₂ t x) α β K)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ∀ᵐ x : Space n, ‖V₂ s x‖ ≤ K + M := by
  have hW (W : ℝ → Space n → ℂ) (h : GaussianBound W α β K) :
      ∀ᵐ x : Space n, ‖W s x‖ ≤ K := by
    filter_upwards [h s hs] with x hx
    have hs0 := hs.1
    exact le_trans (le_mul_of_one_le_left (norm_nonneg _)
      (Real.one_le_exp (by positivity))) hx
  rcases hG with h | h
  · filter_upwards [hW _ h] with x hx
    exact hx.trans (le_add_of_nonneg_right hM)
  · filter_upwards [hW _ h, hV] with x hx hv
    calc
      ‖V₂ s x‖ = ‖((V₁ x : ℂ) + V₂ s x) - (V₁ x : ℂ)‖ := by rw [add_sub_cancel_left]
      _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hx (by simpa using hv))

/-- Duhamel 公式和幺正性给出余项的线性时间界。 -/
private lemma remainder (H : Flow V₁ M μ) {V₂ : ℝ → Space n → ℂ}
    {u₀ : State n} {u F : ℝ → State n} (hu : Mild H V₂ u₀ u F)
    {B : ℝ} (hB : 0 ≤ B)
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, ∀ᵐ x : Space n, ‖V₂ s x‖ ≤ B) :
    ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) 1, ‖u t - H.wave t u₀‖ ≤ C * t := by
  obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hu.1
  refine ⟨B * D, fun t ht => ?_⟩
  rw [(hu.2.2.2 t ht).2, add_sub_cancel_left]
  have hnorm (s : ℝ) (hs : s ∈ uIoc 0 t) :
      ‖H.wave (t - s) (Complex.I • F s)‖ ≤ B * D := by
    rw [uIoc_of_le ht.1] at hs
    have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans ht.2⟩
    rw [LinearIsometryEquiv.norm_map, norm_smul, Complex.norm_I, one_mul]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hD s hs') hB)
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [hu.2.2.1 s hs', hv s hs'] with x hx hvx
    rw [hx, norm_mul]
    exact mul_le_mul_of_nonneg_right hvx (norm_nonneg _)
  simpa only [sub_zero, abs_of_nonneg ht.1] using
    intervalIntegral.norm_integral_le_of_norm_le_const hnorm

end ParabolicEstimate

open ParabolicEstimate

theorem OMA.solution : type_of% @OMA.S_mo_184882_c2.main := by
  intro n _ V₁ V₂ M α β K hM ha hb hK _ _ hV hG μ _ H u₀ u F hu ε he
  constructor
  · have hc := heat_path H hM hu.1 he
    obtain ⟨D, hD⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
    exact MemLp.of_bound (hc.aestronglyMeasurable measurableSet_Icc) D
      ((ae_restrict_mem measurableSet_Icc).mono hD)
  · obtain ⟨C, hC⟩ := remainder H hu (add_nonneg hK hM)
      (fun _ hs => potential_bound hM ha hb hV hG hs)
    rw [← Measure.restrict_congr_set Ioc_ae_eq_Icc]
    refine lt_of_le_of_lt (lintegral_mono_ae (g := fun t =>
      (∫⁻ y, ENNReal.ofReal (kernel ε (H.k y) t) *
        ENNReal.ofReal (factor M * ‖H.U u₀ y‖ ^ 2) ∂μ) +
      ENNReal.ofReal (factor M / (2 * ε) * C ^ 2)) ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact slice H hM he ht u₀ (u t) (hC t ⟨ht.1.le, ht.2⟩)
    · rw [lintegral_add_right _ measurable_const, lintegral_const]
      exact ENNReal.add_lt_top.mpr
        ⟨initial_finite (H.U u₀) H.k H.measurable_k H.lower he.1 (factor_pos M).le,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
