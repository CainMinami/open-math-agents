import OMAStatements.S_mo_487232_c2

/-!
取五维径向函数，在单位球外令其为零。振荡的尺度使 Hajłasz 梯度可由
13 / ‖x‖² 控制，其平方在五维单位球内可积。乘以极坐标权重 r⁴ 后，
径向函数有显式原函数，给出原点的球平均极限 1。趋于原点的一系列球面
上精细代表恒为零，这阻止图像中的路径从原点上方到达单位球面。
-/

open OMA.S_mo_487232_c2
open Filter MeasureTheory Metric Set
open scoped Topology Real

namespace RadialExample

abbrev E := EuclideanSpace ℝ (Fin 5)

noncomputable def wave (t : ℝ) : ℝ :=
  6 * t * Real.sin (t⁻¹ - 1) - Real.cos (t⁻¹ - 1) + 1

noncomputable def profile (r : ℝ) : ℝ := wave (min r 1)

noncomputable def u (x : E) : ℝ := profile ‖x‖

noncomputable def g (x : E) : ℝ :=
  (ball (0 : E) 1).indicator (fun z => 13 / ‖z‖ ^ 2) x

lemma outside {r : ℝ} (hr : 1 ≤ r) : profile r = 0 := by
  simp [profile, min_eq_right hr, wave]

lemma g_nonneg (x : E) : 0 ≤ g x := by
  unfold g
  exact indicator_nonneg (fun z _ => by positivity) x

lemma g_mem : MemLp g 2 volume := by
  have hm : Measurable g := by
    unfold g
    exact Measurable.indicator (by fun_prop) measurableSet_ball
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  have h : IntegrableOn (fun z : E => (13 / ‖z‖ ^ 2 : ℝ) ^ 2) (ball 0 1) := by
    rw [integrableOn_fun_norm_addHaar volume (f := fun t => (13 / t ^ 2) ^ 2)]
    norm_num [E, finrank_euclideanSpace, smul_eq_mul]
    apply (integrableOn_const (C := (169 : ℝ)) (measure_Ioo_lt_top.ne)).congr_fun _ measurableSet_Ioo
    intro t ht
    have ht0 : 0 < t := ht.1
    dsimp
    field_simp
    ring
  refine (h.integrable_indicator measurableSet_ball).congr (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ ball (0 : E) 1 <;> simp [g, indicator, hx] at hx ⊢

lemma u_mem : MemLp u 2 volume := by
  have h := memLp_indicator_const (μ := (volume : Measure E)) 2
    (measurableSet_ball (x := (0 : E)) (ε := 1)) (8 : ℝ) (Or.inr measure_ball_lt_top.ne)
  apply h.mono' (by unfold u profile wave; fun_prop)
  filter_upwards with x
  by_cases hx : ‖x‖ < 1
  · simp only [indicator, mem_ball, dist_zero_right, if_pos hx, u, profile,
      min_eq_left hx.le, wave, Real.norm_eq_abs]
    have hs := abs_le.mp (Real.abs_sin_le_one (‖x‖⁻¹ - 1))
    have hc := abs_le.mp (Real.abs_cos_le_one (‖x‖⁻¹ - 1))
    apply abs_le.mpr
    constructor <;> nlinarith [norm_nonneg x]
  · simp [indicator, hx, u, outside (le_of_not_gt hx)]

/-- 两个正半径上的振荡由较小半径的负二次幂控制。 -/
lemma wave_bound {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb : b ≤ 1) :
    |wave a - wave b| ≤ (b - a) * (13 / a ^ 2) := by
  have hb0 := ha.trans_le hab
  let D := (b - a) / a ^ 2
  have h₁ : b - a ≤ D := by
    exact le_div_iff₀ (sq_pos_of_pos ha) |>.mpr
      (mul_le_of_le_one_right (sub_nonneg.mpr hab) (by nlinarith))
  have hi : |(a⁻¹ - 1) - (b⁻¹ - 1)| ≤ D := by
    have hi : b⁻¹ ≤ a⁻¹ := by simpa only [one_div] using one_div_le_one_div_of_le ha hab
    rw [sub_sub_sub_cancel_right, abs_of_nonneg (sub_nonneg.mpr hi)]
    calc
      a⁻¹ - b⁻¹ = (b - a) / (a * b) := by field_simp
      _ ≤ D := div_le_div_of_nonneg_left (sub_nonneg.mpr hab) (by positivity) (by nlinarith)
  have hs := abs_le.mp ((Real.abs_sin_sub_sin_le _ _).trans hi)
  have hc := abs_le.mp ((Real.abs_cos_sub_cos_le _ _).trans hi)
  have hsin := abs_le.mp (Real.abs_sin_le_one (b⁻¹ - 1))
  have hp : |a * (Real.sin (a⁻¹ - 1) - Real.sin (b⁻¹ - 1))| ≤ D := by
    rw [abs_mul, abs_of_pos ha]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hab.trans hb)).trans (abs_le.mpr hs)
  have hq : |(b - a) * Real.sin (b⁻¹ - 1)| ≤ D := by
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact (mul_le_of_le_one_right (sub_nonneg.mpr hab) (abs_le.mpr hsin)).trans h₁
  rw [show (b - a) * (13 / a ^ 2) = 13 * D by unfold D; ring]
  unfold wave
  have hp' := abs_le.mp hp
  have hq' := abs_le.mp hq
  apply abs_le.mpr
  constructor <;> linarith

lemma ordered_bound {x y : E} (hx : 0 < ‖x‖) (hxy : ‖x‖ ≤ ‖y‖) :
    |u x - u y| ≤ dist x y * (g x + g y) := by
  by_cases h : ‖x‖ < 1
  · have hdist : min ‖y‖ 1 - ‖x‖ ≤ dist x y :=
      (sub_le_sub_right (min_le_left ‖y‖ 1) ‖x‖).trans (by
        rw [dist_comm, dist_eq_norm]
        exact norm_sub_norm_le y x)
    have hgx : g x = 13 / ‖x‖ ^ 2 := by simp [g, indicator, h]
    change |profile ‖x‖ - profile ‖y‖| ≤ _
    unfold profile
    rw [min_eq_left h.le]
    apply (wave_bound hx (le_min hxy h.le) (min_le_right _ _)).trans
    rw [← hgx]
    exact mul_le_mul hdist (le_add_of_nonneg_right (g_nonneg _)) (g_nonneg _) dist_nonneg
  · rw [u, u, outside (le_of_not_gt h), outside ((le_of_not_gt h).trans hxy), sub_self, abs_zero]
    exact mul_nonneg dist_nonneg (add_nonneg (g_nonneg _) (g_nonneg _))

lemma sobolev : IsW12 u := by
  refine ⟨u_mem, g, g_mem, g_nonneg, {0}, measure_singleton _, ?_⟩
  intro x hx y hy
  rcases le_total ‖x‖ ‖y‖ with h | h
  · exact ordered_bound (norm_pos_iff.mpr hx) h
  · rw [abs_sub_comm, dist_comm, add_comm]
    exact ordered_bound (norm_pos_iff.mpr hy) h

lemma int_ball (x : E) (r : ℝ) : IntegrableOn u (ball x r) := by
  have : IsFiniteMeasure (volume.restrict (ball x r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  exact (u_mem.restrict (ball x r)).integrable (by norm_num)

lemma away {x : E} (hx : x ≠ 0) : (x, u x) ∈ fineGraph u := by
  have hx' : 0 < min ‖x‖ 1 := lt_min (norm_pos_iff.mpr hx) one_pos
  have hc : ContinuousAt u x := by
    unfold u profile wave
    fun_prop (disch := exact hx'.ne')
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.mp hc ε hε
  refine ⟨δ, hδ, ?_⟩
  intro r hr hrd
  change 0 < r at hr
  rw [Real.dist_eq, sub_zero, abs_of_pos hr] at hrd
  have hμ := (measure_ball_pos volume x hr).ne'
  obtain ⟨y, hy, hyl⟩ := exists_le_setAverage hμ measure_ball_lt_top.ne (int_ball x r)
  obtain ⟨z, hz, hzu⟩ := exists_setAverage_le hμ measure_ball_lt_top.ne (int_ball x r)
  have hy' := h ((mem_ball.mp hy).trans hrd)
  have hz' := h ((mem_ball.mp hz).trans hrd)
  rw [Real.dist_eq, abs_lt] at hy' hz'
  change dist (⨍ y in ball x r, u y ∂volume) (u x) < ε
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- 五维极坐标公式，带球的半径截断。 -/
lemma polar {r : ℝ} (hr : 0 < r) :
    (∫ x in ball (0 : E) r, u x) =
      5 * volume.real (ball (0 : E) 1) * ∫ t in (0 : ℝ)..r, t ^ 4 * profile t := by
  have h : (ball (0 : E) r).indicator u =
      fun x : E => (Iio r).indicator profile ‖x‖ := by
    funext x
    simp [u, indicator]
  rw [← integral_indicator measurableSet_ball, h, integral_fun_norm_addHaar volume
    ((Iio r).indicator profile)]
  rw [show Module.finrank ℝ E = 5 by simp [E], show 5 - 1 = (4 : ℕ) by decide,
    ← indicator_smul (Iio r) (fun t : ℝ => t ^ 4) profile,
    setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio,
    intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo]
  simp [smul_eq_mul, nsmul_eq_mul, mul_assoc]

noncomputable def primitive (t : ℝ) : ℝ :=
  t ^ 6 * Real.sin (t⁻¹ - 1) + t ^ 5 / 5

lemma primitive_deriv {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1) :
    HasDerivAt primitive (t ^ 4 * profile t) t := by
  have hd := hasDerivAt_id' t
  have hs := ((hasDerivAt_inv ht.ne').sub_const (1 : ℝ)).sin
  unfold primitive profile wave
  rw [min_eq_left ht']
  convert! (((hd.pow 6).mul hs).add ((hd.pow 5).div_const 5)) using 1
  norm_num
  field_simp
  ring

lemma primitive_zero : Tendsto primitive (𝓝[>] 0) (𝓝 0) := by
  have hi : Tendsto (fun t : ℝ => t) (𝓝 0) (𝓝 0) := tendsto_id
  have h : Tendsto (fun t : ℝ => t ^ 6 * Real.sin (t⁻¹ - 1)) (𝓝 0) (𝓝 0) := by
    rw [tendsto_zero_iff_abs_tendsto_zero]
    refine squeeze_zero (fun _ => abs_nonneg _) (g := fun t : ℝ => |t ^ 6|) ?_ ?_
    · intro t
      rw [Function.comp_apply, abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    · simpa using (hi.pow 6).abs
  have h' : Tendsto (fun t : ℝ => t ^ 5 / 5) (𝓝 0) (𝓝 0) := by
    simpa using (hi.pow 5).div_const (5 : ℝ)
  simpa only [zero_add] using! tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi (0 : ℝ)) (h.add h')

lemma radial_integral {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    (∫ t in (0 : ℝ)..r, t ^ 4 * profile t) = primitive r := by
  have hint : IntervalIntegrable (fun t => t ^ 4 * profile t) volume 0 r := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hr.le]
    have h := (integrableOn_fun_norm_addHaar (volume : Measure E) (f := profile)
      (r := r)).mp (int_ball 0 r)
    simpa [E, smul_eq_mul] using h
  have hc : ContinuousAt primitive r := (primitive_deriv hr hr').continuousAt
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto (f := primitive)
    (fa := 0) (fb := primitive r) hr (fun t ht => primitive_deriv ht.1 (ht.2.le.trans hr'))
    hint primitive_zero hc.continuousWithinAt, sub_zero]

lemma mean_formula {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) :
    (⨍ x in ball (0 : E) r, u x ∂volume) = 5 * r * Real.sin (r⁻¹ - 1) + 1 := by
  have hV : volume.real (ball (0 : E) 1) ≠ 0 :=
    (ENNReal.toReal_pos (measure_ball_pos volume _ one_pos).ne' measure_ball_lt_top.ne).ne'
  have hv : volume.real (ball (0 : E) r) = r ^ 5 * volume.real (ball (0 : E) 1) := by
    rw [measureReal_def, Measure.addHaar_ball_of_pos volume _ hr,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]
    simp [E, measureReal_def]
  rw [setAverage_eq, smul_eq_mul, hv, polar hr, radial_integral hr hr', primitive]
  field_simp

/-- 原点的球平均确实收敛，因而该点属于精细代表的定义域。 -/
lemma origin : ((0 : E), (1 : ℝ)) ∈ fineGraph u := by
  change Tendsto (fun r : ℝ => ⨍ x in ball (0 : E) r, u x ∂volume) (𝓝[>] 0) (𝓝 1)
  apply Metric.tendsto_nhdsWithin_nhds.mpr
  intro ε hε
  refine ⟨min 1 (ε / 5), by positivity, ?_⟩
  intro r hr hrd
  change 0 < r at hr
  rw [Real.dist_eq, sub_zero, abs_of_pos hr, lt_min_iff] at hrd
  rw [mean_formula hr hrd.1.le, Real.dist_eq, add_sub_cancel_right,
    abs_mul, abs_of_pos (show 0 < 5 * r by positivity)]
  exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans_lt
    (by linarith [hrd.2])

lemma unique_height {x : E} {a b : ℝ} (ha : (x, a) ∈ fineGraph u)
    (hb : (x, b) ∈ fineGraph u) : a = b := by
  exact tendsto_nhds_unique (f := fun r : ℝ => ⨍ y in ball x r, u y ∂volume)
    (l := 𝓝[>] (0 : ℝ)) ha hb

/-- 任意小的正半径中都有一个使整层球面高度为零。 -/
lemma zero_shell {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ r < δ ∧ r ≤ 1 ∧ profile r = 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (δ⁻¹ / (2 * π))
  have hn' := (div_lt_iff₀ (show 0 < 2 * π by positivity)).mp hn
  let r : ℝ := ((n : ℝ) * (2 * π) + 1)⁻¹
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1 := by
    unfold r
    exact inv_le_one_of_one_le₀ (le_add_of_nonneg_left (by positivity))
  refine ⟨r, hr, inv_lt_of_inv_lt₀ hδ (by linarith), hr', ?_⟩
  have hs : Real.sin ((n : ℝ) * (2 * π)) = 0 := by
    simpa using Real.sin_add_nat_mul_two_pi 0 n
  rw [profile, min_eq_left hr', wave, show r⁻¹ - 1 = (n : ℝ) * (2 * π) by
    unfold r; rw [inv_inv, add_sub_cancel_right], hs, Real.cos_nat_mul_two_pi]
  ring

/-- 路径的紧像上，半径与高度绝对值之和取得严格正的最小值。
介值定理又迫使路径穿过任意靠近原点的零高度球面。 -/
lemma no_path : ¬ IsPathConnected (fineGraph u) := by
  intro hc
  obtain ⟨z, hz⟩ := exists_norm_eq E (show (0 : ℝ) ≤ 1 by norm_num)
  have hz0 : z ≠ 0 := norm_pos_iff.mp (by rw [hz]; norm_num)
  obtain ⟨γ, hγ⟩ := hc.joinedIn _ origin _ (away hz0)
  let R := fun t : unitInterval => ‖(γ t).1‖
  let F := fun t : unitInterval => R t + |(γ t).2|
  have hR : Continuous R := γ.continuous.fst.norm
  have hF : Continuous F := hR.add γ.continuous.snd.abs
  obtain ⟨t, _, ht⟩ := isCompact_univ.exists_isMinOn univ_nonempty hF.continuousOn
  have hp : 0 < F t := by
    by_cases h : (γ t).1 = 0
    · have he : (γ t).2 = 1 := unique_height (x := (γ t).1) (hγ t) (by rw [h]; exact origin)
      simp [F, R, h, he]
    · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr h) (abs_nonneg _)
  obtain ⟨r, hr, hrt, hr1, he⟩ := zero_shell hp
  have hi : r ∈ Icc (R 0) (R 1) := by
    simpa [R, hz] using (show r ∈ Icc (0 : ℝ) 1 from ⟨hr.le, hr1⟩)
  obtain ⟨s, hs, hs'⟩ := isPreconnected_univ.intermediate_value (mem_univ 0) (mem_univ 1)
    hR.continuousOn hi
  change ‖(γ s).1‖ = r at hs'
  have hn : (γ s).1 ≠ 0 := norm_pos_iff.mp (by rw [hs']; exact hr)
  have hy : (γ s).2 = u (γ s).1 := unique_height (hγ s) (away hn)
  have hmin : F t ≤ F s := ht hs
  have hzero : F s = r := by
    change ‖(γ s).1‖ + |(γ s).2| = r
    rw [hy]
    change ‖(γ s).1‖ + |profile ‖(γ s).1‖| = r
    rw [hs', he, abs_zero, add_zero]
  exact hrt.not_ge (hmin.trans_eq hzero)

end RadialExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487232_c2.main) := by
  intro h
  exact RadialExample.no_path (h 5 (by decide) RadialExample.u RadialExample.sobolev)
