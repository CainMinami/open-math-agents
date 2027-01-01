import OMAStatements.S_mo_129138_c2

open OMA.S_mo_129138_c2 Set Metric Filter Topology
open scoped NNReal ENNReal

namespace Univalent
variable {a : ℕ → ℝ} {f : ℂ → ℂ}

private lemma unit : eball (0 : ℂ) 1 = disk := by
  simpa [disk] using (eball_coe (x := (0 : ℂ)) (ε := (1 : ℝ≥0)))

private lemma mem {z : ℂ} : z ∈ disk ↔ ‖z‖ < 1 := by simp [disk]

private lemma expansion (h : HasFPowerSeriesOnBall f (series a) 0 1)
    {z : ℂ} (hz : z ∈ disk) : HasSum (fun n => (a n : ℂ) * z ^ n) (f z) := by
  rw [← unit] at hz
  simpa [series, FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using h.hasSum hz

private lemma diff (h : represents a f) : DifferentiableOn ℂ f disk := by
  rw [← unit]
  exact h.2.1.differentiableOn

private lemma generate (h : parameter a) : ∃ f, represents a f := by
  obtain ⟨ha, hr, ht⟩ := h
  have hs := ((series a).hasFPowerSeriesOnBall (lt_of_lt_of_le zero_lt_one hr)).mono
    zero_lt_one hr
  refine ⟨_, ha, hs, ?_⟩
  intro z hz w hw he
  by_contra hn
  obtain ⟨δ, hd, H⟩ := ht (max ‖z‖ ‖w‖) ((norm_nonneg z).trans (le_max_left _ _))
    (max_lt (mem.mp hz) (mem.mp hw)) _ (dist_pos.mpr hn)
  have hl : Tendsto (fun N => dist (poly a N z) (poly a N w)) atTop
      (𝓝 (dist ((series a).sum z) ((series a).sum w))) :=
    (expansion hs hz).tendsto_sum_nat.dist (expansion hs hw).tendsto_sum_nat
  have hb := ge_of_tendsto hl (H.mono fun N hN =>
    hN z w (le_max_left _ _) (le_max_right _ _) le_rfl)
  rw [he, dist_self] at hb
  exact hd.not_ge hb

private lemma tests (h : represents a f) : parameter a := by
  refine ⟨h.1, h.2.1.r_le, ?_⟩
  intro r hr hr1 ε he
  let B := closedBall (0 : ℂ) r
  let K := (B ×ˢ B) ∩ {p : ℂ × ℂ | ε ≤ dist p.1 p.2}
  have sub : B ⊆ disk := fun z hz => mem.mpr (lt_of_le_of_lt
    (by simpa [B] using hz : ‖z‖ ≤ r) hr1)
  have hc : IsCompact K :=
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
      (isClosed_le continuous_const (continuous_fst.dist continuous_snd))
  by_cases hn : K.Nonempty
  · have cf := (diff h).continuousOn
    have cfK : ContinuousOn (fun p : ℂ × ℂ => dist (f p.1) (f p.2)) K := by
      have c1 : ContinuousOn (fun p : ℂ × ℂ => f p.1) K :=
        cf.comp continuous_fst.continuousOn (fun _ hp => sub hp.1.1)
      have c2 : ContinuousOn (fun p : ℂ × ℂ => f p.2) K :=
        cf.comp continuous_snd.continuousOn (fun _ hp => sub hp.1.2)
      simpa only [dist_eq_norm, Pi.sub_apply] using (c1.sub c2).norm
    obtain ⟨p, hp, hmin⟩ := hc.exists_isMinOn hn cfK
    have hd : 0 < dist (f p.1) (f p.2) := dist_pos.mpr fun eq =>
      (dist_pos.mp (he.trans_le hp.2)) (h.2.2 (sub hp.1.1) (sub hp.1.2) eq)
    let d := dist (f p.1) (f p.2) / 3
    have dp : 0 < d := by unfold d; positivity
    refine ⟨d, dp, ?_⟩
    obtain ⟨s, hrs, hs⟩ := exists_between hr1
    let t : ℝ≥0 := ⟨s, hr.trans hrs.le⟩
    have ht : (t : ℝ≥0∞) < 1 := by
      rw [← ENNReal.coe_one, ENNReal.coe_lt_coe]
      exact hs
    have hu := tendstoUniformlyOn_iff.mp (h.2.1.tendstoUniformlyOn ht) d dp
    filter_upwards [hu] with N hN
    intro z w hz hw hzw
    have approx (x : ℂ) (hx : ‖x‖ ≤ r) : dist (f x) (poly a N x) < d := by
      have hx' : x ∈ ball (0 : ℂ) (t : ℝ) := by rw [mem_ball, dist_zero_right]; exact hx.trans_lt hrs
      simpa [FormalMultilinearSeries.partialSum, poly, series,
        FormalMultilinearSeries.ofScalars_apply_eq, mul_comm] using hN x hx'
    have hm : dist (f p.1) (f p.2) ≤ dist (f z) (f w) :=
      hmin (show (z,w) ∈ K from ⟨⟨by simpa [B] using hz, by simpa [B] using hw⟩, hzw⟩)
    have tr := dist_triangle4 (f z) (poly a N z) (poly a N w) (f w)
    rw [dist_comm (poly a N w) (f w)] at tr
    have e : dist (f p.1) (f p.2) = 3 * d := by unfold d; ring
    linarith [approx z hz, approx w hw]
  · refine ⟨1, one_pos, Eventually.of_forall ?_⟩
    intro N z w hz hw hzw
    exact (hn ⟨(z,w), ⟨by simpa [B] using hz, by simpa [B] using hw⟩, hzw⟩).elim

private lemma unique {b : ℕ → ℝ} {g : ℂ → ℂ} (h : represents a f) (k : represents b g) :
    EqOn f g disk ↔ a = b := by
  constructor
  · intro e
    have ev : f =ᶠ[𝓝 0] g := by
      filter_upwards [ball_mem_nhds (0 : ℂ) one_pos] with z hz using e hz
    have eq := (h.2.1.hasFPowerSeriesAt.congr ev).eq_formalMultilinearSeries
      k.2.1.hasFPowerSeriesAt
    funext n
    simpa [series, FormalMultilinearSeries.ofScalars_apply_eq] using
      congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p n (fun _ => 1)) eq
  · rintro rfl z hz
    exact (expansion h.2.1 hz).unique (expansion k.2.1 hz)

private lemma inside {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) : (x : ℂ) ∈ disk := by
  simpa [mem, abs_lt] using hx

private lemma realExpansion (h : represents a f) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    HasSum (fun n => a n * x ^ n) (f x).re := by
  simpa [← Complex.ofReal_pow, ← Complex.ofReal_mul] using
    Complex.hasSum_re (expansion h.2.1 (inside hx))

private lemma realEq (h : represents a f) {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    (realSum a x : ℂ) = f x := by
  have H := Complex.hasSum_ofReal.mpr (realExpansion h hx).summable.hasSum
  simp only [Complex.ofReal_mul, Complex.ofReal_pow] at H
  exact H.unique (expansion h.2.1 (inside hx))

private lemma cont (h : represents a f) : ContinuousOn (realSum a) (Ioo (-1) 1) := by
  have hc : ContinuousOn (fun x : ℝ => (f x).re) (Ioo (-1) 1) :=
    Complex.continuous_re.comp_continuousOn
      ((diff h).continuousOn.comp Complex.continuous_ofReal.continuousOn
        (fun _ hx => inside hx))
  exact hc.congr fun _ hx => (realExpansion h hx).tsum_eq

private lemma mono (h : represents a f) : StrictMonoOn (realSum a) (Ioo (-1) 1) := by
  intro x hx y hy hxy
  let r := max |x| |y|
  have hr : 0 ≤ r := (abs_nonneg x).trans (le_max_left _ _)
  have hr1 : r < 1 := max_lt (abs_lt.mpr hx) (abs_lt.mpr hy)
  have sub : Icc (-r) r ⊆ Ioo (-1 : ℝ) 1 := fun _ hz =>
    ⟨(neg_lt_neg hr1).trans_le hz.1, hz.2.trans_lt hr1⟩
  have le : -r ≤ r := neg_le_self hr
  have bound : realSum a (-r) ≤ realSum a r := by
    have H := (realExpansion h (sub (left_mem_Icc.mpr le))).summable.hasSum
    have G := (realExpansion h (sub (right_mem_Icc.mpr le))).summable.hasSum
    apply (le_abs_self _).trans
    apply H.norm_le_of_bounded G
    intro n
    simp [Real.norm_eq_abs, abs_of_nonneg hr, abs_of_nonneg (h.1.2.2 n)]
  have inj : InjOn (realSum a) (Icc (-r) r) := by
    intro u hu v hv e
    apply Complex.ofReal_injective
    apply h.2.2 (inside (sub hu)) (inside (sub hv))
    rw [← realEq h (sub hu), ← realEq h (sub hv), e]
  exact ContinuousOn.strictMonoOn_of_injOn_Icc le bound ((cont h).mono sub) inj
    (abs_le.mp (le_max_left _ _)) (abs_le.mp (le_max_right _ _)) hxy

private lemma traceReal (h : represents a f) (y : ℝ) :
    (y : ℂ) ∈ f '' disk ↔ y ∈ realSum a '' Ioo (-1) 1 := by
  constructor
  · rintro ⟨z, hz, e⟩
    have hc : (starRingEnd ℂ) z ∈ disk := by simpa [mem] using hz
    have H := (expansion h.2.1 hz).map Complex.conjCLE Complex.conjCLE.continuous
    have E : f ((starRingEnd ℂ) z) = f z := by
      apply (expansion h.2.1 hc).unique
      simpa [Function.comp_def, e] using H
    have eq := Complex.conj_eq_iff_re.mp (h.2.2 hc hz E)
    have hx : z.re ∈ Ioo (-1 : ℝ) 1 := by
      have hz' : (z.re : ℂ) ∈ disk := eq.symm ▸ hz
      simpa [mem, abs_lt] using hz'
    refine ⟨z.re, hx, Complex.ofReal_injective ?_⟩
    rw [realEq h hx, eq, e]
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, inside hx, (realEq h hx).symm⟩

private lemma blow (h : represents a f) (ha : ¬ Summable a) :
    Tendsto (realSum a) (𝓝[<] 1) atTop := by
  apply Filter.tendsto_atTop.mpr
  intro b
  obtain ⟨s, hs⟩ : ∃ s : Finset ℕ, b < ∑ n ∈ s, a n := by
    by_contra! hb
    exact ha (summable_of_sum_le h.1.2.2 hb)
  have hc : Continuous (fun x : ℝ => ∑ n ∈ s, a n * x ^ n) := by fun_prop
  have ht : ∀ᶠ x in 𝓝[<] (1 : ℝ), b < ∑ n ∈ s, a n * x ^ n :=
    (hc.continuousWithinAt : ContinuousWithinAt (fun x : ℝ => ∑ n ∈ s, a n * x ^ n) (Iio 1) 1).eventually
      (Ioi_mem_nhds (a := b) (by simpa using hs))
  filter_upwards [ht, Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with x hb hx
  have hx' : x ∈ Ioo (-1 : ℝ) 1 := ⟨(by linarith [hx.1]), hx.2⟩
  exact hb.le.trans ((realExpansion h hx').summable.sum_le_tsum s
    (fun n _ => mul_nonneg (h.1.2.2 n) (pow_nonneg hx.1.le n)))

private lemma ray (h : represents a f) (hz : f 0 = 0)
    (ht : Tendsto (realSum a) (𝓝[<] 1) atTop) :
    ∀ y : ℝ, 0 ≤ y → (y : ℂ) ∈ f '' disk := by
  intro y hy
  obtain ⟨x, hx, he⟩ := ((eventually_mem_set.mpr
    (Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1))).and (ht.eventually (eventually_ge_atTop y))).exists
  have sub : Icc 0 x ⊆ Ioo (-1 : ℝ) 1 := fun _ hu =>
    ⟨neg_one_lt_zero.trans_le hu.1, hu.2.trans_lt hx.2⟩
  have h0 : realSum a 0 = 0 := by
    simpa [hz, realSum] using (realExpansion h (sub (left_mem_Icc.mpr hx.1.le))).tsum_eq
  apply (traceReal h y).mpr
  exact image_mono sub (intermediate_value_Icc hx.1.le ((cont h).mono sub)
    (show y ∈ Icc (realSum a 0) (realSum a x) from ⟨h0.le.trans hy, he⟩))

private lemma divergent (h : represents a f)
    (H : ∀ y : ℝ, 0 ≤ y → (y : ℂ) ∈ f '' disk) : ¬ Summable a := by
  intro ha
  have hp : 0 ≤ ∑' n, a n := tsum_nonneg h.1.2.2
  obtain ⟨z, hz, he⟩ := H ((∑' n, a n) + 1) (by positivity)
  have bound : ‖f z‖ ≤ ∑' n, a n := by
    apply (expansion h.2.1 hz).norm_le_of_bounded ha.hasSum
    intro n
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.1.2.2 n)]
    exact mul_le_of_le_one_right (h.1.2.2 n) (pow_le_one₀ (norm_nonneg z) (mem.mp hz).le)
  rw [he, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at bound
  linarith

private lemma bounded (h : represents a f) (hz : f 0 = 0) :
    Bornology.IsBounded (f '' disk) ↔ Summable a := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
  constructor
  · rintro ⟨r, hr⟩
    by_contra hn
    have hp : 0 ≤ |r| + 1 := by positivity
    have H := hr (ray h hz (blow h hn) _ hp)
    rw [mem_closedBall, dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hp] at H
    linarith [le_abs_self r]
  · intro ha
    refine ⟨∑' n, a n, ?_⟩
    rintro _ ⟨z, hz', rfl⟩
    rw [mem_closedBall, dist_zero_right]
    apply (expansion h.2.1 hz').norm_le_of_bounded ha.hasSum
    intro n
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (h.1.2.2 n)]
    exact mul_le_of_le_one_right (h.1.2.2 n) (pow_le_one₀ (norm_nonneg z) (mem.mp hz').le)

private lemma endpoints (h : represents a f) (ha : Summable a) (y : ℝ) :
    (y : ℂ) ∈ f '' disk ↔ y ∈ Ioo (∑' n, a n * (-1 : ℝ) ^ n) (∑' n, a n) := by
  have hc : ContinuousOn (realSum a) (Icc (-1) 1) := by
    apply continuousOn_tsum (f := fun n x => a n * x ^ n) (fun _ => by fun_prop) ha
    intro n x hx
    rw [norm_mul, norm_pow, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h.1.2.2 n)]
    exact mul_le_of_le_one_right (h.1.2.2 n) (pow_le_one₀ (abs_nonneg x) (abs_le.mpr hx))
  have h1 : realSum a 1 = ∑' n, a n := by simp [realSum]
  rw [traceReal h, ← h1]
  change y ∈ realSum a '' Ioo (-1) 1 ↔ y ∈ Ioo (realSum a (-1)) (realSum a 1)
  refine ⟨?_, fun hy => intermediate_value_Ioo (by norm_num) hc hy⟩
  rintro ⟨x, hx, rfl⟩
  obtain ⟨u, h₁, h₂⟩ := exists_between hx.1
  obtain ⟨v, h₃, h₄⟩ := exists_between hx.2
  have hu : u ∈ Ioo (-1 : ℝ) 1 := ⟨h₁, h₂.trans hx.2⟩
  have hv : v ∈ Ioo (-1 : ℝ) 1 := ⟨hx.1.trans h₃, h₄⟩
  have hl : Tendsto (realSum a) (𝓝[>] (-1)) (𝓝 (realSum a (-1))) :=
    (hc _ (left_mem_Icc.mpr (by norm_num))).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsGT (by norm_num : (-1 : ℝ) < 1)) Ioo_subset_Icc_self)
  have hr : Tendsto (realSum a) (𝓝[<] 1) (𝓝 (realSum a 1)) :=
    (hc _ (right_mem_Icc.mpr (by norm_num))).mono_of_mem_nhdsWithin
      (mem_of_superset (Ioo_mem_nhdsLT (by norm_num : (-1 : ℝ) < 1)) Ioo_subset_Icc_self)
  constructor
  · refine lt_of_le_of_lt (le_of_tendsto hl ?_) (mono h hu hx h₂)
    filter_upwards [Ioo_mem_nhdsGT h₁] with t ht
    exact (mono h ⟨ht.1, ht.2.trans hu.2⟩ hu ht.2).le
  · refine lt_of_lt_of_le (mono h hx hv h₃) (ge_of_tendsto hr ?_)
    filter_upwards [Ioo_mem_nhdsLT h₄] with t ht
    exact (mono h hv ⟨hv.1.trans ht.1, ht.2⟩ ht.1).le

end Univalent

open Univalent in
theorem OMA.solution : type_of% @OMA.S_mo_129138_c2.main := by
  refine ⟨fun _ => ⟨generate, fun ⟨_, h⟩ => tests h⟩, fun _ _ _ _ => Univalent.unique, ?_⟩
  intro a f h
  have hz : f 0 = 0 := by
    simpa [series, FormalMultilinearSeries.ofScalars_apply_eq, h.1.1] using
      (h.2.1.coeff_zero (fun _ => 1)).symm
  have hd : HasDerivAt f (a 1 : ℂ) 0 := by
    simpa [series, FormalMultilinearSeries.ofScalars_apply_eq] using
      h.2.1.hasFPowerSeriesAt.hasDerivAt
  exact ⟨diff h, hz, hd, Univalent.mono h, traceReal h, endpoints h, bounded h hz,
    ⟨divergent h, fun ha => ray h hz (blow h ha)⟩,
    ⟨blow h, fun ht => divergent h (ray h hz ht)⟩⟩
