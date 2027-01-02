import OMAStatements.S_mo_406684_c2

open MeasureTheory Measure Set Filter Metric Module
open scoped NNReal ENNReal Topology

/- The disintegration and dense-direction arguments and the Morrey section
   below adapt Mathlib/Analysis/Calculus/Rademacher.lean by Sébastien Gouëzel,
   copyright (c) 2023 Sébastien Gouëzel, Apache 2.0. The modification makes
   existence of the line derivatives an explicit input throughout, supplied
   here solely by the directional rising sun estimate. -/
namespace SunProof
open OMA.S_mo_406684_c2

variable {n : ℕ} {C : ℝ≥0} {f : Space n → ℝ}

private theorem along (hf : LipschitzWith C f) (p v : Space n) :
    LipschitzWith (C * ‖v‖₊) (fun t : ℝ => f (p + t • v)) := by
  apply hf.comp (g := fun t : ℝ => p + t • v)
  rw [lipschitzWith_iff_norm_sub_le]
  intro a b
  simp [← sub_smul, norm_smul, mul_comm]

/- 在两个端点高度之间，每个高度的最后一个交点都受光。 -/
private theorem last_crossing {g : ℝ → ℝ} (hg : Continuous g) {a b : ℝ} (hab : a ≤ b) :
    Ioo (g b) (g a) ⊆ g '' (Ico a b \ shadow g b) := by
  intro z hz
  let S := Icc a b ∩ g ⁻¹' {z}
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_singleton.preimage hg)
  obtain ⟨w, hw, hwz⟩ := intermediate_value_Icc' hab hg.continuousOn
    (show z ∈ Icc (g b) (g a) from ⟨hz.1.le, hz.2.le⟩)
  obtain ⟨x, hx, hmax⟩ := hS.exists_isGreatest ⟨w, hw, hwz⟩
  have hxz : g x = z := hx.2
  have hxb : x < b := hx.1.2.lt_of_ne (fun e => hz.1.ne (e ▸ hxz))
  refine ⟨x, ⟨⟨hx.1.1, hxb⟩, ?_⟩, hxz⟩
  rintro ⟨y, hy, hxy⟩
  obtain ⟨t, ht, htz⟩ := intermediate_value_Icc' hy.2 hg.continuousOn
    (show z ∈ Icc (g b) (g y) from ⟨hz.1.le, hxz ▸ hxy.le⟩)
  exact (hy.1.trans_le ht.1).not_ge (hmax (show t ∈ S from
    ⟨⟨hx.1.1.trans (hy.1.le.trans ht.1), ht.2⟩, htz⟩))

private theorem sun (n : ℕ) : DirectionalSun n := by
  intro C f hf p v q a b hab
  let g := fun t : ℝ => f (p + t • v) - q * t
  let S := Ico a b \ shadow g b
  have hg : LipschitzWith (C * ‖v‖₊ + ‖q‖₊) g :=
    (along hf p v).sub (lipschitzWith_smul q)
  have cover := last_crossing hg.continuous hab
  refine ⟨cover, ?_⟩
  have bound : volume (g '' S) ≤ ((C * ‖v‖₊ + ‖q‖₊ : ℝ≥0) : ℝ≥0∞) * volume S := by
    simpa using hg.hausdorffMeasure_image_le (d := 1) zero_le_one S
  have fin : volume S ≠ ∞ := measure_ne_top_of_subset sdiff_subset measure_Ico_lt_top.ne
  have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top fin)
    ((measure_mono cover).trans bound)
  rw [Real.volume_Ioo, ENNReal.toReal_ofReal', ENNReal.toReal_mul, ENNReal.coe_toReal] at h
  simp only [NNReal.coe_add, NNReal.coe_mul, coe_nnnorm, Real.norm_eq_abs] at h
  exact (le_max_left (g a - g b) 0).trans h

/- 持续处于阴影中的点，右侧任意近处都有更高的点。 -/
private def persistent (g : ℝ → ℝ) : Set ℝ :=
  ⋂ r : ℚ, (Ici (r : ℝ) ∪ shadow g r)

private theorem measurable_persistent {g : ℝ → ℝ} (hg : Continuous g) :
    MeasurableSet (persistent g) := by
  apply MeasurableSet.iInter
  intro r
  apply measurableSet_Ici.union
  apply IsOpen.measurableSet
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨y, hy, hxy⟩
  filter_upwards [gt_mem_nhds hy.1, hg.continuousAt.eventually (gt_mem_nhds hxy)]
    with t ht hty using ⟨y, ⟨ht, hy.2⟩, hty⟩

private theorem lit_subset (g : ℝ → ℝ) {a b : ℝ} {B : Set ℝ} (hB : Ico a b ⊆ B) :
    Ico a b \ shadow g b ⊆ B \ persistent g := by
  rintro x ⟨hx, hs⟩
  refine ⟨hB hx, fun hp => hs ?_⟩
  obtain ⟨r, hxr, hrb⟩ := exists_rat_btwn hx.2
  obtain ⟨y, hy, hxy⟩ := (mem_iInter.mp hp r).resolve_left (not_le.mpr hxr)
  exact ⟨y, ⟨hy.1, hy.2.trans hrb.le⟩, hxy⟩

/- 在 S 的密度点，球内缺失的长度乘以固定常数 K 仍为半径的高阶无穷小。 -/
private theorem density {S : Set ℝ} (hS : MeasurableSet S) (K : ℝ) :
    ∀ᵐ x ∂(volume : Measure ℝ), x ∈ S → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ y in 𝓝[≠] x, K * volume.real (closedBall x |y - x| \ S) < ε * |y - x| := by
  rw [← ae_restrict_iff' hS]
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div.{0,0} volume S 1]
    with x hx
  have hd := hx (fun _ : ℝ => x) (fun y => ‖y - x‖) (tendsto_norm_sub_self_nhdsNE x)
    (by filter_upwards with y using mem_closedBall_self (by positivity))
  have hr : Tendsto (fun y => volume.real (S ∩ closedBall x |y - x|) /
      volume.real (closedBall x |y - x|)) (𝓝[≠] x) (𝓝 1) := by
    simpa only [Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_one,
      Real.norm_eq_abs, Measure.real] using (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hd
  have hlim : Tendsto (fun y => K * 2 * (1 - volume.real (S ∩ closedBall x |y - x|) /
      volume.real (closedBall x |y - x|))) (𝓝[≠] x) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := K * 2)).mul
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hr)
  intro ε hε
  filter_upwards [hlim.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with y hy hne
  have hpos : 0 < |y - x| := abs_pos.mpr (sub_ne_zero.mpr hne)
  have he := measureReal_inter_add_sdiff (μ := volume) (s := closedBall x |y - x|) hS
    measure_closedBall_lt_top.ne
  rw [inter_comm, Real.volume_real_closedBall hpos.le] at he
  rw [Real.volume_real_closedBall hpos.le] at hy
  calc
    _ = K * 2 * (1 - volume.real (S ∩ closedBall x |y - x|) /
        (2 * |y - x|)) * |y - x| := by
      rw [show volume.real (closedBall x |y - x| \ S) = 2 * |y - x| -
        volume.real (S ∩ closedBall x |y - x|) by linarith]
      field_simp
    _ < _ := mul_lt_mul_of_pos_right hy hpos

/- 若右侧差商在任意近处都能超过 q，则几乎处处有双侧差商的下极限至少为 q。
   对以 x 和 y 为端点的线段应用受光部分的长度估计。 -/
private theorem tilt (hs : DirectionalSun n) (hf : LipschitzWith C f)
    (p v : Space n) (q : ℝ) :
    let F := fun t : ℝ => f (p + t • v)
    ∀ᵐ x ∂(volume : Measure ℝ), (∃ᶠ y in 𝓝[>] x, q < slope F x y) →
      ∀ a : ℝ, a < q → ∀ᶠ y in 𝓝[≠] x, a < slope F x y := by
  intro F
  let g := fun t => F t - q * t
  let K : ℝ := C * ‖v‖ + |q|
  have hg : Continuous g := (along hf p v).continuous.sub (continuous_const.mul continuous_id)
  filter_upwards [density (measurable_persistent hg) K] with x hx
  intro hq a ha
  have hp : x ∈ persistent g := by
    apply mem_iInter.mpr
    intro r
    rcases le_or_gt (r : ℝ) x with h | h
    · exact Or.inl h
    obtain ⟨y, hy, hxy⟩ := frequently_iff.mp hq (Ioc_mem_nhdsGT h)
    rw [slope_def_field, lt_div_iff₀ (sub_pos.mpr hy.1)] at hxy
    exact Or.inr ⟨y, hy, by dsimp [g]; linarith⟩
  filter_upwards [hx hp (q - a) (sub_pos.mpr ha), self_mem_nhdsWithin] with y hy hne
  have drop (u w : ℝ) (huw : u ≤ w) (hB : Ico u w ⊆ closedBall x |y - x|) :
      g u - g w < (q - a) * |y - x| := by
    apply lt_of_le_of_lt (hs C f hf p v q u w huw).2
    apply lt_of_le_of_lt _ hy
    exact mul_le_mul_of_nonneg_left (measureReal_mono (lit_subset g hB)
      (measure_ne_top_of_subset sdiff_subset measure_closedBall_lt_top.ne)) (by positivity)
  rw [slope_def_field]
  rcases lt_or_gt_of_ne (show y ≠ x from hne) with h | h
  · have d := drop y x h.le (by
      rw [Real.closedBall_eq_Icc, abs_of_neg (sub_neg.mpr h)]
      intro z hz
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    rw [abs_of_neg (sub_neg.mpr h)] at d
    rw [lt_div_iff_of_neg (sub_neg.mpr h)]
    dsimp [g] at d
    linarith
  · have d := drop x y h.le (by
      rw [Real.closedBall_eq_Icc, abs_of_pos (sub_pos.mpr h)]
      intro z hz
      exact ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    rw [abs_of_pos (sub_pos.mpr h)] at d
    rw [lt_div_iff₀ (sub_pos.mpr h)]
    dsimp [g] at d
    linarith

/- 对正负两个函数同时使用有理斜率，得到双侧差商趋于右侧上极限。 -/
private theorem on_line (hs : DirectionalSun n) (hf : LipschitzWith C f) (p v : Space n) :
    ∀ᵐ x ∂(volume : Measure ℝ), DifferentiableAt ℝ (fun t : ℝ => f (p + t • v)) x := by
  let F := fun t : ℝ => f (p + t • v)
  have low := ae_all_iff.mpr (fun q : ℚ => tilt hs hf p v q)
  have high := ae_all_iff.mpr (fun q : ℚ => tilt hs hf.neg p v (-(q : ℝ)))
  filter_upwards [low, high] with x hl hh
  let K : ℝ := C * ‖v‖
  have hb : ∀ᶠ y in 𝓝[>] x, |slope F x y| ≤ K := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : 0 < y - x := sub_pos.mpr hy
    rw [slope_def_field, abs_div, abs_of_pos hy', div_le_iff₀ hy']
    simpa only [F, K, Real.norm_eq_abs, abs_of_pos hy', NNReal.coe_mul, coe_nnnorm] using
      (along hf p v).norm_sub_le y x
  have hu : IsBoundedUnder (· ≤ ·) (𝓝[>] x) (slope F x) :=
    isBoundedUnder_of_eventually_le (hb.mono fun _ h => (abs_le.mp h).2)
  have hd : IsBoundedUnder (· ≥ ·) (𝓝[>] x) (slope F x) :=
    isBoundedUnder_of_eventually_ge (hb.mono fun _ h => (abs_le.mp h).1)
  let L := limsup (slope F x) (𝓝[>] x)
  suffices HasDerivAt F L x from this.differentiableAt
  rw [hasDerivAt_iff_tendsto_slope, tendsto_order]
  constructor
  · intro a ha
    obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn ha
    exact hl q (frequently_lt_of_lt_limsup hd.isCoboundedUnder_le h₂) a h₁
  · intro b hb'
    obtain ⟨q, h₁, h₂⟩ := exists_rat_btwn hb'
    have hfreq : ∃ᶠ y in 𝓝[>] x, -(q : ℝ) < slope (fun t => -F t) x y := by
      apply Eventually.frequently
      filter_upwards [eventually_lt_of_limsup_lt h₁ hu] with y hy
      rw [slope_neg]
      exact neg_lt_neg hy
    filter_upwards [hh q hfreq (-b) (neg_lt_neg h₂)] with y hy
    change -b < slope (fun t => -F t) x y at hy
    rwa [slope_neg, neg_lt_neg_iff] at hy

/- 沿平行直线分解 Lebesgue 测度。 -/
private theorem directions (hs : DirectionalSun n) (hf : LipschitzWith C f) (v : Space n) :
    ∀ᵐ x ∂(volume : Measure (Space n)), LineDifferentiableAt ℝ f x v := by
  let L : ℝ →L[ℝ] Space n := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  refine ae_mem_of_ae_add_linearMap_mem L.toLinearMap volume volume
    (measurableSet_lineDifferentiableAt hf.continuous) ?_
  intro p
  filter_upwards [on_line hs hf p v] with s hs'
  have h : DifferentiableAt ℝ (fun t : ℝ => f (p + t • v)) (s + 0) := by simpa using hs'
  have h' : DifferentiableAt ℝ (fun t : ℝ => s + t) 0 := differentiableAt_id.const_add _
  change LineDifferentiableAt ℝ f (p + s • v) v
  simp only [LineDifferentiableAt]
  convert! h.comp 0 h' with _ t
  simp only [add_assoc, Function.comp_apply, add_smul]

section Morrey

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [IsAddHaarMeasure μ]
  {C D : ℝ≥0} {f g : E → ℝ}

omit [FiniteDimensional ℝ E] [IsAddHaarMeasure μ] in
private theorem forward_limit
    (hf : LipschitzWith C f)
    (df : ∀ v, ∀ᵐ x ∂μ, LineDifferentiableAt ℝ f x v) (hg : Integrable g μ) (v : E) :
    Tendsto (fun (t : ℝ) ↦ ∫ x, (t⁻¹ • (f (x + t • v) - f x)) * g x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, lineDeriv ℝ f x v * g x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun x ↦ (C * ‖v‖) * ‖g x‖)
  · filter_upwards with t
    apply AEStronglyMeasurable.mul ?_ hg.aestronglyMeasurable
    apply aestronglyMeasurable_const.fun_smul
    apply AEStronglyMeasurable.sub _ hf.continuous.measurable.aestronglyMeasurable
    apply AEMeasurable.aestronglyMeasurable
    exact hf.continuous.measurable.comp_aemeasurable' (aemeasurable_id'.add_const _)
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    filter_upwards with x
    calc ‖t⁻¹ • (f (x + t • v) - f x) * g x‖
      = (t⁻¹ * ‖f (x + t • v) - f x‖) * ‖g x‖ := by simp [norm_mul, ht.le]
    _ ≤ (t⁻¹ * (C * ‖(x + t • v) - x‖)) * ‖g x‖ := by
      gcongr; exact LipschitzWith.norm_sub_le hf (x + t • v) x
    _ = (C * ‖v‖) * ‖g x‖ := by simp [field, norm_smul, abs_of_nonneg ht.le]
  · exact hg.norm.const_mul _
  · filter_upwards [df v] with x hx
    exact hx.hasLineDerivAt.tendsto_slope_zero_right.mul tendsto_const_nhds

private theorem test_limit
    (hf : LipschitzWith C f)
    (df : ∀ v, ∀ᵐ x ∂μ, LineDifferentiableAt ℝ f x v) (h'f : HasCompactSupport f) (hg : Continuous g) (v : E) :
    Tendsto (fun (t : ℝ) ↦ ∫ x, (t⁻¹ • (f (x + t • v) - f x)) * g x ∂μ) (𝓝[>] 0)
      (𝓝 (∫ x, lineDeriv ℝ f x v * g x ∂μ)) := by
  let K := cthickening (‖v‖) (tsupport f)
  have K_compact : IsCompact K := IsCompact.cthickening h'f
  apply tendsto_integral_filter_of_dominated_convergence
      (K.indicator (fun x ↦ (C * ‖v‖) * ‖g x‖))
  · filter_upwards with t
    apply AEStronglyMeasurable.mul ?_ hg.aestronglyMeasurable
    apply aestronglyMeasurable_const.fun_smul
    apply AEStronglyMeasurable.sub _ hf.continuous.measurable.aestronglyMeasurable
    apply AEMeasurable.aestronglyMeasurable
    exact hf.continuous.measurable.comp_aemeasurable' (aemeasurable_id'.add_const _)
  · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
    have t_pos : 0 < t := ht.1
    filter_upwards with x
    by_cases hx : x ∈ K
    · calc ‖t⁻¹ • (f (x + t • v) - f x) * g x‖
        = (t⁻¹ * ‖f (x + t • v) - f x‖) * ‖g x‖ := by simp [norm_mul, t_pos.le]
      _ ≤ (t⁻¹ * (C * ‖(x + t • v) - x‖)) * ‖g x‖ := by
        gcongr; exact LipschitzWith.norm_sub_le hf (x + t • v) x
      _ = (C * ‖v‖) * ‖g x‖ := by simp [field, norm_smul, abs_of_nonneg t_pos.le]
      _ = K.indicator (fun x ↦ (C * ‖v‖) * ‖g x‖) x := by rw [indicator_of_mem hx]
    · have A : f x = 0 := by
        rw [← Function.notMem_support]
        contrapose hx
        exact self_subset_cthickening _ (subset_tsupport _ hx)
      have B : f (x + t • v) = 0 := by
        rw [← Function.notMem_support]
        contrapose hx
        apply mem_cthickening_of_dist_le _ _ (‖v‖) (tsupport f) (subset_tsupport _ hx)
        simp only [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg t_pos.le]
        exact mul_le_of_le_one_left (norm_nonneg v) ht.2
      simp only [B, A, _root_.sub_self, smul_eq_mul, mul_zero, zero_mul, norm_zero]
      exact indicator_nonneg (fun y _hy ↦ by positivity) _
  · rw [integrable_indicator_iff K_compact.measurableSet]
    exact ContinuousOn.integrableOn_compact K_compact (by fun_prop)
  · filter_upwards [df v] with x hx
    exact hx.hasLineDerivAt.tendsto_slope_zero_right.mul tendsto_const_nhds

/-- Integration by parts formula for the line derivative of Lipschitz functions, assuming one of
them is compactly supported. -/
private theorem integral_lineDeriv_mul_eq
    (hf : LipschitzWith C f)
    (df : ∀ v, ∀ᵐ x ∂μ, LineDifferentiableAt ℝ f x v) (hg : LipschitzWith D g)
    (dg : ∀ v, ∀ᵐ x ∂μ, LineDifferentiableAt ℝ g x v) (h'g : HasCompactSupport g) (v : E) :
    ∫ x, lineDeriv ℝ f x v * g x ∂μ = ∫ x, lineDeriv ℝ g x (-v) * f x ∂μ := by
  /- 固定 t 时平移变量可得两个差商积分相等，再用支配收敛定理取极限。 -/
  have A : Tendsto (fun (t : ℝ) ↦ ∫ x, (t⁻¹ • (f (x + t • v) - f x)) * g x ∂μ) (𝓝[>] 0)
              (𝓝 (∫ x, lineDeriv ℝ f x v * g x ∂μ)) :=
    forward_limit
      hf df (hg.continuous.integrable_of_hasCompactSupport h'g) v
  have B : Tendsto (fun (t : ℝ) ↦ ∫ x, (t⁻¹ • (g (x + t • (-v)) - g x)) * f x ∂μ) (𝓝[>] 0)
              (𝓝 (∫ x, lineDeriv ℝ g x (-v) * f x ∂μ)) :=
    test_limit hg dg h'g hf.continuous (-v)
  suffices S1 : ∀ (t : ℝ), ∫ x, (t⁻¹ • (f (x + t • v) - f x)) * g x ∂μ =
                            ∫ x, (t⁻¹ • (g (x + t • (-v)) - g x)) * f x ∂μ by
    simp only [S1] at A; exact tendsto_nhds_unique A B
  intro t
  suffices S2 : ∫ x, (f (x + t • v) - f x) * g x ∂μ = ∫ x, f x * (g (x + t • (-v)) - g x) ∂μ by
    simp only [smul_eq_mul, mul_assoc, integral_const_mul, S2, mul_comm (f _)]
  have S3 : ∫ x, f (x + t • v) * g x ∂μ = ∫ x, f x * g (x + t • (-v)) ∂μ := by
    rw [← integral_add_right_eq_self _ (t • (-v))]; simp
  simp_rw [_root_.sub_mul, _root_.mul_sub]
  rw [integral_sub, integral_sub, S3]
  · apply Continuous.integrable_of_hasCompactSupport
    · exact hf.continuous.mul (hg.continuous.comp (continuous_add_const _))
    · exact (h'g.comp_homeomorph (Homeomorph.addRight (t • (-v)))).mul_left
  · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport h'g.mul_left
  · apply Continuous.integrable_of_hasCompactSupport
    · exact (hf.continuous.comp (continuous_add_const _)).mul hg.continuous
    · exact h'g.mul_left
  · exact (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport h'g.mul_left

/-- The line derivative of a Lipschitz function is almost everywhere linear with respect to fixed
coefficients. -/
private theorem ae_lineDeriv_sum_eq
    (hf : LipschitzWith C f)
    (df : ∀ v, ∀ᵐ x ∂μ, LineDifferentiableAt ℝ f x v)
    {ι : Type*} (s : Finset ι) (a : ι → ℝ) (v : ι → E) :
    ∀ᵐ x ∂μ, lineDeriv ℝ f x (∑ i ∈ s, a i • v i) = ∑ i ∈ s, a i • lineDeriv ℝ f x (v i) := by
  /- Morrey 的方法将方向导数转移到光滑紧支撑测试函数上，再用其微分的线性性。 -/
  apply ae_eq_of_integral_contDiff_smul_eq (hf.locallyIntegrable_lineDeriv _)
    (locallyIntegrable_finsetSum _ (fun i hi ↦ (hf.locallyIntegrable_lineDeriv (v i)).smul (a i)))
    (fun g g_smooth g_comp ↦ ?_)
  simp_rw [Finset.smul_sum]
  have A : ∀ i ∈ s, Integrable (fun x ↦ g x • (a i • fun x ↦ lineDeriv ℝ f x (v i)) x) μ :=
    fun i hi ↦ (g_smooth.continuous.integrable_of_hasCompactSupport g_comp).smul_of_top_left
      ((hf.memLp_lineDeriv (v i)).const_smul (a i))
  rw [integral_finsetSum _ A]
  suffices S1 : ∫ x, lineDeriv ℝ f x (∑ i ∈ s, a i • v i) * g x ∂μ
      = ∑ i ∈ s, a i * ∫ x, lineDeriv ℝ f x (v i) * g x ∂μ by
    dsimp only [smul_eq_mul, Pi.smul_apply]
    simp_rw [← mul_assoc, mul_comm _ (a _), mul_assoc, integral_const_mul, mul_comm (g _), S1]
  suffices S2 : ∫ x, (∑ i ∈ s, a i * fderiv ℝ g x (v i)) * f x ∂μ =
                  ∑ i ∈ s, a i * ∫ x, fderiv ℝ g x (v i) * f x ∂μ by
    obtain ⟨D, g_lip⟩ : ∃ D, LipschitzWith D g :=
      ContDiff.lipschitzWith_of_hasCompactSupport g_comp g_smooth (by simp)
    have dg : ∀ v, ∀ᵐ x ∂μ, LineDifferentiableAt ℝ g x v :=
      fun v => .of_forall fun x =>
        (g_smooth.differentiable (by simp) x).lineDifferentiableAt
    simp_rw [integral_lineDeriv_mul_eq hf df g_lip dg g_comp]
    simp_rw [(g_smooth.differentiable (by simp)).differentiableAt.lineDeriv_eq_fderiv]
    simp only [map_neg, _root_.map_sum, map_smul, smul_eq_mul, neg_mul]
    simp only [integral_neg, mul_neg, Finset.sum_neg_distrib, neg_inj]
    exact S2
  suffices B : ∀ i ∈ s, Integrable (fun x ↦ a i * (fderiv ℝ g x (v i) * f x)) μ by
    simp_rw [Finset.sum_mul, mul_assoc, integral_finsetSum s B, integral_const_mul]
  intro i _hi
  let L : StrongDual ℝ E → ℝ := fun f ↦ f (v i)
  change Integrable (fun x ↦ a i * ((L ∘ (fderiv ℝ g)) x * f x)) μ
  refine (Continuous.integrable_of_hasCompactSupport ?_ ?_).const_mul _
  · exact ((g_smooth.continuous_fderiv (by simp)).clm_apply continuous_const).mul
      hf.continuous
  · exact ((g_comp.fderiv ℝ).comp_left rfl).mul_right

/- 通过一组基上的方向导数构造线性映射，再对可数多个方向取共同的满测集。 -/

private theorem ae_exists_fderiv_of_countable
    (hf : LipschitzWith C f)
    (df : ∀ v, ∀ᵐ x ∂μ, LineDifferentiableAt ℝ f x v) {s : Set E} (hs : s.Countable) :
    ∀ᵐ x ∂μ, ∃ (L : StrongDual ℝ E), ∀ v ∈ s, HasLineDerivAt ℝ f (L v) x v := by
  have B := Basis.ofVectorSpace ℝ E
  have I1 : ∀ᵐ (x : E) ∂μ, ∀ v ∈ s, lineDeriv ℝ f x (∑ i, (B.repr v i) • B i) =
                                  ∑ i, B.repr v i • lineDeriv ℝ f x (B i) :=
    (ae_ball_iff hs).2 (fun v _ ↦ ae_lineDeriv_sum_eq hf df _ _ _)
  have I2 : ∀ᵐ (x : E) ∂μ, ∀ v ∈ s, LineDifferentiableAt ℝ f x v :=
    (ae_ball_iff hs).2 (fun v _ ↦ df v)
  filter_upwards [I1, I2] with x hx h'x
  let L : StrongDual ℝ E :=
    LinearMap.toContinuousLinearMap (B.constr ℝ (fun i ↦ lineDeriv ℝ f x (B i)))
  refine ⟨L, fun v hv ↦ ?_⟩
  have J : L v = lineDeriv ℝ f x v := by convert! (hx v hv).symm <;> simp [L, B.sum_repr v]
  simpa [J] using (h'x v hv).hasLineDerivAt

end Morrey

private theorem rademacher (hs : DirectionalSun n) (hf : LipschitzWith C f) :
    ∀ᵐ x ∂(volume : Measure (Space n)), DifferentiableAt ℝ f x := by
  obtain ⟨s, hcount, hdense⟩ := TopologicalSpace.exists_countable_dense (Space n)
  have hclosure : sphere 0 1 ⊆ closure s := by
    rw [hdense.closure_eq]
    exact subset_univ _
  filter_upwards [ae_exists_fderiv_of_countable hf (directions hs hf) hcount]
  rintro x ⟨L, hL⟩
  exact (hf.hasFDerivAt_of_hasLineDerivAt_of_closure hclosure hL).differentiableAt

end SunProof

theorem OMA.solution : type_of% @OMA.S_mo_406684_c2.main := by
  intro n
  have hs := SunProof.sun n
  exact ⟨hs, fun _ _ hf => SunProof.rademacher hs hf⟩
