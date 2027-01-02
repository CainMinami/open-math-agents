import OMAStatements.S_mo_158039_c2

open OMA.S_mo_158039_c2
open Filter Topology MeasureTheory Asymptotics Complex
open scoped ArithmeticFunction.Moebius

namespace MertensProof

private lemma M_zero {x : ℝ} (hx : x < 1) : M x = 0 := by
  simp [M, Nat.floor_eq_zero.mpr hx]

private lemma M_loc : LocallyIntegrableOn M (Set.Ioi 0) := by
  have h : LocallyIntegrableOn M (Set.Ici 0) := by
    unfold M
    simpa using locallyIntegrableOn_mul_sum_Icc (m := 1) (fun n ↦ (μ n : ℂ))
      (le_refl (0 : ℝ)) (locallyIntegrableOn_const 1)
  exact h.mono_set Set.Ioi_subset_Ici_self

private lemma M_growth (h : M =O[atTop] scale) {r : ℝ} (hr : 1 / 2 < r) :
    M =O[atTop] fun x : ℝ ↦ x ^ r := by
  refine h.trans (((isBigO_refl (fun x : ℝ ↦ x ^ (1 / 2 : ℝ)) atTop).mul
    (isLittleO_log_rpow_atTop (sub_pos.mpr hr)).isBigO).congr' .rfl ?_)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [← Real.rpow_add hx, show (1 / 2 : ℝ) + (r - 1 / 2) = r by ring]

private lemma M_mellin (s : ℂ) :
    mellin M (-s) = ∫ x in Set.Ioi (1 : ℝ), M x * (x : ℂ) ^ (-s - 1) := by
  let f (x : ℝ) := M x * (x : ℂ) ^ (-s - 1)
  have he : (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1) • M x) = (Set.Ici 1).indicator f := by
    funext x
    by_cases hx : 1 ≤ x
    · rw [Set.indicator_of_mem (Set.mem_Ici.mpr hx), smul_eq_mul, mul_comm]
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ici (1 : ℝ) from hx),
        M_zero (lt_of_not_ge hx), smul_zero]
  have hs : Set.Ici (1 : ℝ) ⊆ Set.Ioi 0 :=
    fun x hx ↦ Set.mem_Ioi.mpr (zero_lt_one.trans_le (Set.mem_Ici.mp hx))
  rw [mellin, he, setIntegral_indicator measurableSet_Ici, Set.inter_eq_self_of_subset_right hs,
    integral_Ici_eq_integral_Ioi]

private lemma M_regular (h : M =O[atTop] scale) {s : ℂ} (hs : 1 / 2 < s.re) :
    IntegrableOn (fun x : ℝ ↦ M x * (x : ℂ) ^ (-s - 1)) (Set.Ioi 1) ∧
    DifferentiableAt ℂ (fun z ↦ mellin M (-z)) s := by
  obtain ⟨r, hr, hrs⟩ := exists_between hs
  have hb : M =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ (-(-s.re - 1))) := by
    refine isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
      with x hx
    rw [M_zero hx, norm_zero, one_mul]
    exact norm_nonneg _
  have ht : M =O[atTop] fun x : ℝ ↦ x ^ (- -r) := by simpa using M_growth h hr
  have hu : (-s).re < -r := by simpa
  have hl : -s.re - 1 < (-s).re := by simp
  constructor
  · have hi : MellinConvergent M (-s) := mellinConvergent_of_isBigO_rpow M_loc ht hu hb hl
    unfold MellinConvergent at hi
    refine (hi.mono_set (Set.Ioi_subset_Ioi zero_le_one)).congr_fun ?_ measurableSet_Ioi
    intro x _
    exact mul_comm ((x : ℂ) ^ (-s - 1)) (M x)
  · exact (mellin_differentiableAt_of_isBigO_rpow M_loc ht hu hb hl).comp s differentiableAt_id.neg

private lemma initial (h : M =O[atTop] scale) {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s * (s * mellin M (-s)) = 1 := by
  have hn := (M_growth h (r := 1) (by norm_num)).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsum : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (μ k : ℂ)) =O[atTop]
      fun n ↦ (n : ℝ) ^ (1 : ℝ) := by simpa [M, Function.comp_def] using hn
  have eq := LSeries_eq_mul_integral _ zero_le_one hs
    (ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs) hsum
  rw [M_mellin, show -s - 1 = -(s + 1) by ring, ← LSeries_one_eq_riemannZeta hs]
  unfold M
  rw [← eq, LSeries_one_mul_Lseries_moebius hs]

/- 先把 ζ 在 1 处的极点消去，再在整个半平面上用恒等定理。 -/
private lemma reciprocal (h : M =O[atTop] scale) {s : ℂ} (hs : 1 / 2 < s.re) (hne : s ≠ 1) :
    riemannZeta s * (s * mellin M (-s)) = 1 := by
  let U := {z : ℂ | 1 / 2 < z.re}
  let F (z : ℂ) := riemannZeta₁ z * (z * mellin M (-z))
  have hu : IsOpen U := isOpen_lt continuous_const continuous_re
  have hd : AnalyticOnNhd ℂ F U := by
    refine DifferentiableOn.analyticOnNhd ?_ hu
    intro z hz
    exact ((differentiable_riemannZeta₁ z).mul
      (differentiableAt_id.mul (M_regular h hz).2)).differentiableWithinAt
  have he : F =ᶠ[𝓝 2] (fun z ↦ z - 1) := by
    have hn : {z : ℂ | 1 < z.re} ∈ 𝓝 2 :=
      (isOpen_lt continuous_const continuous_re).mem_nhds (by norm_num)
    filter_upwards [hn] with z hz
    have h1 : z ≠ 1 := by
      intro e
      subst z
      exact (lt_irrefl (1 : ℝ)) hz
    have hi := initial h (s := z) hz
    rw [riemannZeta_eq_inv_sub_mul h1, mul_assoc, ← div_eq_inv_mul,
      div_eq_iff (sub_ne_zero.mpr h1), one_mul] at hi
    exact hi
  have hG : AnalyticOnNhd ℂ (fun z : ℂ ↦ z - 1) U :=
    fun _ _ ↦ analyticAt_id.sub analyticAt_const
  have eq : F s = s - 1 :=
    hd.eqOn_of_preconnected_of_eventuallyEq hG (convex_halfSpace_re_gt _).isPreconnected
      (by norm_num [U] : (2 : ℂ) ∈ U) he hs
  rw [riemannZeta_eq_inv_sub_mul hne, mul_assoc, ← div_eq_inv_mul,
    div_eq_iff (sub_ne_zero.mpr hne), one_mul]
  exact eq

private lemma on_line (h : M =O[atTop] scale) (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1)
    (hz : riemannZeta s = 0) : s.re = 1 / 2 := by
  have hne : s ≠ 1 := fun e ↦ h1.ne (by simp [e])
  rcases lt_trichotomy s.re (1 / 2) with hl | he | hr
  · have hn (n : ℕ) : s ≠ -n := by
      intro e
      rw [e, neg_re, natCast_re] at h0
      exact (not_lt_of_ge (neg_nonpos.mpr (Nat.cast_nonneg n))) h0
    have hs : 1 / 2 < (1 - s).re := by rw [sub_re, one_re]; linarith
    have hi := reciprocal h hs (by simpa using (ne_zero_of_re_pos h0))
    rw [riemannZeta_one_sub hn hne, hz, mul_zero, zero_mul] at hi
    exact (zero_ne_one hi).elim
  · exact he
  · have hi := reciprocal h hr hne
    rw [hz, zero_mul] at hi
    exact (zero_ne_one hi).elim

private lemma M_le {x : ℝ} (hx : 0 ≤ x) : ‖M x‖ ≤ x := by
  calc
    ‖M x‖ ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, ‖(μ n : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := by
      refine Finset.sum_le_sum fun n _ ↦ ?_
      norm_cast
      exact ArithmeticFunction.abs_moebius_le_one
    _ ≤ x := by simpa [Nat.card_Icc] using Nat.floor_le hx

private lemma uniform {a : ℝ} (ha : 0 < a)
    (he : ∀ᶠ x in atTop, ‖M x‖ ≤ a * ‖scale x‖) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 < x → ‖M x‖ ≤ C + a * scale x := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 he
  refine ⟨max T 0, le_max_right _ _, fun x hx ↦ ?_⟩
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hsc : 0 ≤ scale x := mul_nonneg (Real.rpow_nonneg hx0.le _) (Real.log_nonneg hx.le)
  rcases le_total T x with ht | ht
  · simpa [Real.norm_eq_abs, abs_of_nonneg hsc] using
      (hT x ht).trans (le_add_of_nonneg_left (le_max_right T (0 : ℝ)))
  · exact ((M_le hx0.le).trans (ht.trans (le_max_left _ _))).trans
      (le_add_of_nonneg_right (mul_nonneg ha.le hsc))

/- 由 log x ≤ x^(d/2)/(d/2)，把积分控制在幂函数的积分之下。
   保留常数项 C 的系数 d，使同一估计也适用于 little-o 条件。 -/
private lemma power_bound {a C d x : ℝ} (ha : 0 < a) (hC : 0 ≤ C) (hd : 0 < d) (hx : 1 < x)
    (hm : ‖M x‖ ≤ C + a * scale x) :
    ‖M x‖ ≤ (C + a / (d / 2)) * x ^ (1 / 2 + d / 2) := by
  have h0 : 0 < x := zero_lt_one.trans hx
  rw [add_mul]
  refine hm.trans (add_le_add ?_ ?_)
  · exact le_mul_of_one_le_right hC (Real.one_le_rpow hx.le (by positivity))
  · rw [scale, Real.rpow_add h0]
    calc
      _ ≤ a * (x ^ (1 / 2 : ℝ) * (x ^ (d / 2) / (d / 2))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (Real.log_le_rpow_div h0.le (half_pos hd)) (by positivity)) ha.le
      _ = _ := by ring

private lemma mean_bound {a C : ℝ} (ha : 0 < a) (hC : 0 ≤ C)
    (hm : ∀ x : ℝ, 1 < x → ‖M x‖ ≤ C + a * scale x)
    {s : ℂ} (hs : s.re = 1 / 2) {d : ℝ} (hd : 0 < d) :
    ‖abelMean s d‖ ≤ 2 * C * d + 4 * a := by
  let B := C + a / (d / 2)
  let p := -1 - d / 2
  have hp : p < -1 := by unfold p; linarith
  have hi : IntegrableOn (fun x : ℝ ↦ x ^ p) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt hp zero_lt_one
  have hb : ‖∫ x in Set.Ioi (1 : ℝ), M x * (x : ℂ) ^ (-(s + d) - 1)‖ ≤
      ∫ x in Set.Ioi (1 : ℝ), B * x ^ p := by
    apply norm_integral_le_of_norm_le (hi.const_mul B)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : 0 < x := zero_lt_one.trans hx
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos hx0]
    refine (mul_le_mul_of_nonneg_right (power_bound ha hC hd hx (hm x hx))
      (Real.rpow_nonneg hx0.le _)).trans_eq ?_
    rw [mul_assoc, ← Real.rpow_add hx0, sub_re, neg_re, add_re, ofReal_re, one_re, hs]
    congr 1
    congr 1
    unfold p
    ring
  rw [abelMean, norm_mul, norm_pow, Complex.norm_of_nonneg hd.le]
  refine (mul_le_mul_of_nonneg_left hb (sq_nonneg d)).trans_eq ?_
  rw [integral_const_mul, integral_Ioi_rpow_of_lt hp zero_lt_one, Real.one_rpow]
  unfold p B
  have h : -1 - d / 2 + 1 = -(d / 2) := by ring
  rw [h]
  field_simp
  ring

private lemma mean_bounded (h : M =O[atTop] scale) {s : ℂ} (hs : s.re = 1 / 2) :
    IsBoundedUnder (· ≤ ·) (𝓝[>] (0 : ℝ)) (norm ∘ abelMean s) := by
  obtain ⟨a, ha, he⟩ := h.exists_pos
  obtain ⟨C, hC, hm⟩ := uniform ha he.bound
  refine ⟨2 * C + 4 * a, eventually_map.mpr ?_⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with d hd hd'
  exact (mean_bound ha hC hm hs hd).trans
    (add_le_add (mul_le_of_le_one_right (by positivity : 0 ≤ 2 * C) (le_of_lt hd')) le_rfl)

private lemma mean_zero (h : M =o[atTop] scale) {s : ℂ} (hs : s.re = 1 / 2) :
    Tendsto (abelMean s) (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have ha : 0 < ε / 8 := by positivity
  obtain ⟨C, hC, hm⟩ := uniform ha (h.def ha)
  have lt : ∀ᶠ d : ℝ in 𝓝 0, 2 * C * d + 4 * (ε / 8) < ε :=
    (show Continuous (fun d : ℝ ↦ 2 * C * d + 4 * (ε / 8)) by fun_prop).continuousAt.eventually
      (gt_mem_nhds (by dsimp; linarith))
  filter_upwards [self_mem_nhdsWithin, lt.filter_mono nhdsWithin_le_nhds] with d hd hlt
  rw [dist_zero_right]
  exact (mean_bound ha hC hm hs hd).trans_lt hlt

private lemma step_limit : Tendsto (fun d : ℝ ↦ (d : ℂ)) (𝓝[>] 0) (𝓝 0) := by
  simpa using (continuous_ofReal.continuousWithinAt (x := (0 : ℝ))
    (s := Set.Ioi 0)).tendsto

private lemma shift_limit (s : ℂ) :
    Tendsto (fun d : ℝ ↦ s + (d : ℂ)) (𝓝[>] 0) (𝓝 s) := by
  simpa only [add_zero] using step_limit.const_add s

private lemma line_ne_one {s : ℂ} (hs : s.re = 1 / 2) : s ≠ 1 := by
  intro e
  norm_num [e] at hs

/- 从右侧靠近临界线。每消去一次 ζ 的零点，等式右边就少一个 d。 -/
private lemma identity_sq (h : M =O[atTop] scale) {s : ℂ} (hs : s.re = 1 / 2) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, (riemannZeta (s + d) * (s + d)) * abelMean s d = (d : ℂ)^2 := by
  filter_upwards [self_mem_nhdsWithin, (shift_limit s).eventually_ne (line_ne_one hs)] with d hd hn
  have hp : 1 / 2 < (s + d).re := by
    rw [add_re, ofReal_re, hs]
    exact lt_add_of_pos_right _ hd
  have hi := reciprocal h hp hn
  rw [M_mellin] at hi
  unfold abelMean
  linear_combination (d : ℂ)^2 * hi

private lemma remove_factor {f : ℂ → ℂ} {s : ℂ} (hf : f s = 0) {d : ℝ} (hd : 0 < d)
    {v : ℂ} (he : f (s + d) * (s + d) * abelMean s d = (d : ℂ) * v) :
    dslope f s (s + d) * (s + d) * abelMean s d = v := by
  have heq : (d : ℂ) * dslope f s (s + d) = f (s + d) := by
    simpa only [add_sub_cancel_left, smul_eq_mul] using sub_smul_dslope_of_zero hf (s + d)
  apply mul_left_cancel₀ (ofReal_ne_zero.mpr hd.ne')
  rw [← mul_assoc, ← mul_assoc, heq, he]

private lemma identity_linear (h : M =O[atTop] scale) {s : ℂ} (hs : s.re = 1 / 2)
    (hz : riemannZeta s = 0) :
    ∀ᶠ d : ℝ in 𝓝[>] 0, dslope riemannZeta s (s + d) * (s + d) * abelMean s d = (d : ℂ) := by
  filter_upwards [self_mem_nhdsWithin, identity_sq h hs] with d hd hi
  exact remove_factor hz hd (by rw [hi, sq])

private lemma cancel_limit {P Q A : ℝ → ℂ} {c : ℂ} (hc : c ≠ 0)
    (hp : Tendsto P (𝓝[>] 0) (𝓝 c)) (hq : Tendsto Q (𝓝[>] 0) (𝓝 0))
    (he : ∀ᶠ d in 𝓝[>] 0, P d * A d = Q d) : Tendsto A (𝓝[>] 0) (𝓝 0) := by
  have ht := hq.div hp hc
  rw [zero_div] at ht
  refine ht.congr' ?_
  filter_upwards [hp.eventually_ne hc, he] with d hn hi
  exact (div_eq_iff hn).mpr (by rw [mul_comm, hi])

private lemma vanishes (h : M =O[atTop] scale) {s : ℂ} (hs : s.re = 1 / 2)
    (hn : ¬ (riemannZeta s = 0 ∧ deriv riemannZeta s = 0)) :
    Tendsto (abelMean s) (𝓝[>] 0) (𝓝 0) := by
  have hs0 : s ≠ 0 := ne_zero_of_re_pos (by rw [hs]; norm_num)
  have hd := differentiableAt_riemannZeta (line_ne_one hs)
  have ht := shift_limit s
  by_cases hz : riemannZeta s = 0
  · have hds := continuousAt_dslope_same.mpr hd
    have hd0 : dslope riemannZeta s s ≠ 0 := by
      rw [dslope_same]
      exact fun e ↦ hn ⟨hz, e⟩
    exact cancel_limit (mul_ne_zero hd0 hs0) ((hds.tendsto.comp ht).mul ht)
      step_limit (identity_linear h hs hz)
  · have hq := step_limit.pow 2
    rw [zero_pow (by decide : (2 : ℕ) ≠ 0)] at hq
    exact cancel_limit (mul_ne_zero hz hs0) ((hd.continuousAt.tendsto.comp ht).mul ht)
      hq (identity_sq h hs)

/- 在重零点再除一次。平均值有界，故剩余连续因子在极限点非零，
   从而平均值收敛到其倒数。 -/
private lemma limit_of_multiple (h : M =O[atTop] scale) {s : ℂ} (hs : s.re = 1 / 2)
    (hz : riemannZeta s = 0) (hd : deriv riemannZeta s = 0) :
    ∃ c : ℂ, c ≠ 0 ∧ Tendsto (abelMean s) (𝓝[>] 0) (𝓝 c) := by
  let f := dslope riemannZeta s
  let G (z : ℂ) := dslope f s z * z
  have hf : f s = 0 := (dslope_same _ _).trans hd
  have he : ∀ᶠ d : ℝ in 𝓝[>] 0, G (s + d) * abelMean s d = 1 := by
    filter_upwards [self_mem_nhdsWithin, identity_linear h hs hz] with d hd' hi
    exact remove_factor hf hd' (by rw [mul_one]; exact hi)
  have hu : ({1}ᶜ : Set ℂ) ∈ 𝓝 s := isOpen_compl_singleton.mem_nhds (line_ne_one hs)
  have hdf : DifferentiableAt ℂ f s :=
    ((Complex.differentiableOn_dslope hu).mpr differentiableOn_riemannZeta).differentiableAt hu
  have hG : ContinuousAt G s := (continuousAt_dslope_same.mpr hdf).mul continuousAt_id
  have ht : Tendsto (fun d : ℝ ↦ G (s + d)) (𝓝[>] 0) (𝓝 (G s)) :=
    hG.tendsto.comp (shift_limit s)
  have hne : G s ≠ 0 := by
    intro e
    rw [e] at ht
    have hp := ht.zero_mul_isBoundedUnder_le (mean_bounded h hs)
    exact zero_ne_one (tendsto_nhds_unique_of_eventuallyEq hp tendsto_const_nhds he)
  refine ⟨(G s)⁻¹, inv_ne_zero hne, (ht.inv₀ hne).congr' ?_⟩
  filter_upwards [he] with d hi
  exact inv_eq_of_mul_eq_one_right hi

end MertensProof

open MertensProof

theorem OMA.solution : type_of% @OMA.S_mo_158039_c2.main := by
  intro h
  refine ⟨on_line h, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro s hs
    constructor
    · intro d hd
      have hp : 1 / 2 < (s + d).re := by
        rw [add_re, ofReal_re, hs]
        exact lt_add_of_pos_right _ hd
      exact (M_regular h hp).1
    · by_cases hz : riemannZeta s = 0 ∧ deriv riemannZeta s = 0
      · obtain ⟨c, hc, hl⟩ := limit_of_multiple h hs hz.1 hz.2
        exact ⟨c, hl, iff_of_true hc hz⟩
      · exact ⟨0, vanishes h hs hz, iff_of_false (not_not_intro rfl) hz⟩
  · rintro ⟨s, h0, h1, hz, hd⟩
    have hs := on_line h s h0 h1 hz
    obtain ⟨c, hc, hl⟩ := limit_of_multiple h hs hz hd
    exact ⟨s, hs, fun hlim ↦ hc (tendsto_nhds_unique hl hlim)⟩
  · rintro ⟨s, hs, hn⟩
    refine ⟨s, by rw [hs]; norm_num, by rw [hs]; norm_num, ?_⟩
    exact of_not_not fun hne ↦ hn (vanishes h hs hne)
  · intro ho s h0 h1 hz hd
    have hs := on_line h s h0 h1 hz
    obtain ⟨c, hc, hl⟩ := limit_of_multiple h hs hz hd
    exact hc (tendsto_nhds_unique hl (mean_zero ho hs))
