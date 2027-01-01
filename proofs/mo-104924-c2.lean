import OMAStatements.S_mo_104924_c2

open OMA.S_mo_104924_c2 Set Filter Metric
open scoped Topology ContDiff InnerProductSpace

namespace MolecularContinuation

variable {D H : Type} [NormedAddCommGroup D] [NormedSpace ℂ D] [CompleteSpace D]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/- 本征向量方向由归一化确定，正交补上的方程由孤立能级条件求解。 -/
private theorem regular (J A : D →L[ℂ] H) (B : D →L[ℂ] D →L[ℂ] ℂ)
    (v : D) (e : ℝ) (hb : B v v = 1) (hne : J v ≠ 0)
    (he : A v = (e : ℂ) • J v) (hs : SimpleLevel J A v e)
    (hsym : ∀ u, ⟪J v, A u⟫_ℂ = ⟪A v, J u⟫_ℂ)
    (L : (D × ℂ) →L[ℂ] (H × ℂ))
    (hL : ∀ u c, L (u, c) =
      ((A - (e : ℂ) • J) u - c • J v, B v u + B u v)) :
    L.IsInvertible := by
  obtain ⟨hker, hr⟩ := hs
  let S := A - (e : ℂ) • J
  have hv : S v = 0 := sub_eq_zero.mpr he
  have hn : ⟪J v, J v⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr hne
  have orth (u : D) : ⟪J v, S u⟫_ℂ = 0 := by
    change ⟪J v, A u - (e : ℂ) • J u⟫_ℂ = 0
    rw [inner_sub_right, hsym, he, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, sub_self]
  have hzero : ∀ x, L x = 0 → x = 0 := by
    rintro ⟨u,c⟩ hx
    rw [hL] at hx
    have h1 : S u = c • J v := sub_eq_zero.mp (congrArg Prod.fst hx)
    have h2 : B v u + B u v = 0 := congrArg Prod.snd hx
    have ho := orth u
    rw [h1, inner_smul_right] at ho
    have hc := (mul_eq_zero.mp ho).resolve_right hn
    rw [hc, zero_smul] at h1
    obtain ⟨d, rfl⟩ := hker u (sub_eq_zero.mp h1)
    simp only [map_smul, smul_apply, hb, smul_eq_mul, mul_one] at h2
    have hd : d = 0 := by linear_combination h2 / 2
    rw [hd, zero_smul, hc]
    rfl
  have hinj : Function.Injective L := by
    intro x y hxy
    exact sub_eq_zero.mp (hzero (x - y) (by rw [map_sub, hxy, sub_self]))
  have hsurj : Function.Surjective L := by
    rintro ⟨w, b⟩
    let a := ⟪J v, w⟫_ℂ / ⟪J v, J v⟫_ℂ
    have hw : ⟪J v, w - a • J v⟫_ℂ = 0 := by
      rw [inner_sub_right, inner_smul_right, div_mul_cancel₀ _ hn, sub_self]
    obtain ⟨u, hu⟩ := hr _ hw
    change S u = w - a • J v at hu
    let d := (b - (B v u + B u v)) / 2
    refine ⟨(u + d • v, -a), ?_⟩
    rw [hL]
    apply Prod.ext
    · change S (u + d • v) - (-a) • J v = w
      rw [map_add, map_smul, hv, smul_zero, add_zero, hu, neg_smul, sub_neg_eq_add,
        sub_add_cancel]
    · change B v (u + d • v) + B (u + d • v) v = b
      simp only [map_add, map_smul, add_apply,
        smul_apply, hb, smul_eq_mul, mul_one]
      unfold d
      ring
  exact ⟨ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr hinj)
    (LinearMap.range_eq_top.mpr hsurj), rfl⟩

private noncomputable def equation (J : D →L[ℂ] H) (A : ℂ → D →L[ℂ] H)
    (B : D →L[ℂ] D →L[ℂ] ℂ) (p : ℂ × D × ℂ) : H × ℂ :=
  (A p.1 p.2.1 - p.2.2 • J p.2.1, B p.2.1 p.2.1)

omit [CompleteSpace D] [CompleteSpace H] in
private theorem linearization (J : D →L[ℂ] H) (A : ℂ → D →L[ℂ] H)
    (B : D →L[ℂ] D →L[ℂ] ℂ) (t : ℂ) (v : D) (e : ℂ)
    (hd : DifferentiableAt ℂ (equation J A B) (t,v,e)) (u : D) (c : ℂ) :
    (fderiv ℂ (equation J A B) (t,v,e) ∘L ContinuousLinearMap.inr ℂ ℂ (D × ℂ)) (u,c) =
      ((A t - e • J) u - c • J v, B v u + B u v) := by
  let P := ContinuousLinearMap.fst ℂ D ℂ
  let Q := ContinuousLinearMap.snd ℂ D ℂ
  have h₁ := hd.hasFDerivAt.comp (v,e) (hasFDerivAt_prodMk_right (𝕜 := ℂ) t (v,e))
  have h₂ := (((A t).comp P).hasFDerivAt (x := (v,e)) |>.sub
    (Q.hasFDerivAt.smul (J.comp P).hasFDerivAt)).prodMk
      ((B.comp P).hasFDerivAt.clm_apply P.hasFDerivAt)
  rw [h₁.unique h₂]
  simp [P, Q, sub_sub]

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℂ G] [CompleteSpace G]

private theorem re_mem {t r : ℝ} {z : ℂ} (hz : z ∈ ball (t : ℂ) r) :
    (z.re : ℂ) ∈ ball (t : ℂ) r := by
  rw [mem_ball, Complex.dist_of_im_eq (by simp), Real.dist_eq, Complex.ofReal_re,
    Complex.ofReal_re]
  rw [mem_ball, dist_eq_norm] at hz
  simpa using (Complex.abs_re_le_norm (z - t)).trans_lt hz

/- 两个以实数为中心的圆盘若相交，交集包含交点的实部及其一段实邻域。 -/
omit [CompleteSpace G] in
private theorem compatible (g : ℝ → ℂ → G) (r : ℝ → ℝ) (b : ℝ → G)
    (ha : ∀ t, AnalyticOnNhd ℂ (g t) (ball (t : ℂ) (r t)))
    (hr : ∀ t s : ℝ, (s : ℂ) ∈ ball (t : ℂ) (r t) → g t s = b s)
    {t u : ℝ} {z : ℂ} (ht : z ∈ ball (t : ℂ) (r t)) (hu : z ∈ ball (u : ℂ) (r u)) :
    g t z = g u z := by
  let W := ball (t : ℂ) (r t) ∩ ball (u : ℂ) (r u)
  have hw : (z.re : ℂ) ∈ W := ⟨re_mem ht, re_mem hu⟩
  have hopen : IsOpen W := isOpen_ball.inter isOpen_ball
  have hc : Convex ℝ W := (convex_ball _ _).inter (convex_ball _ _)
  have ht' : AnalyticOnNhd ℂ (g t) W := (ha t).mono inter_subset_left
  have hu' : AnalyticOnNhd ℂ (g u) W := (ha u).mono inter_subset_right
  refine ht'.eqOn_of_preconnected_of_frequently_eq hu' hc.isPreconnected hw ?_ ⟨ht, hu⟩
  have htend : Tendsto Complex.ofReal (𝓝[≠] z.re) (𝓝[≠] (z.re : ℂ)) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
      (fun _ h => by simpa using h)
  apply htend.frequently
  apply Eventually.frequently
  have hmem : ∀ᶠ w in 𝓝[≠] (z.re : ℂ), w ∈ W :=
    mem_nhdsWithin_of_mem_nhds (hopen.mem_nhds hw)
  filter_upwards [htend.eventually hmem] with s hs
  exact (hr t s hs.1).trans (hr u s hs.2).symm

private theorem glue (b : ℝ → G) (P : ℂ → G → Prop)
    (hl : ∀ t : ℝ, ∃ g : ℂ → G, AnalyticAt ℂ g (t : ℂ) ∧
      (∀ᶠ z in 𝓝 (t : ℂ), P z (g z)) ∧ ∀ᶠ (s : ℝ) in 𝓝 t, g (s : ℂ) = b s) :
    ∃ (U : Set ℂ) (w : ℂ → G), IsOpen U ∧ (∀ t : ℝ, (t : ℂ) ∈ U) ∧
      AnalyticOnNhd ℂ w U ∧ (∀ t : ℝ, w t = b t) ∧ ∀ z ∈ U, P z (w z) := by
  choose g ha hp he using hl
  have hball (t : ℝ) : ∃ r : ℝ, 0 < r ∧
      AnalyticOnNhd ℂ (g t) (ball (t : ℂ) r) ∧
      (∀ s : ℝ, (s : ℂ) ∈ ball (t : ℂ) r → g t s = b s) ∧
      ∀ z ∈ ball (t : ℂ) r, P z (g t z) := by
    have ht : Tendsto Complex.re (𝓝 (t : ℂ)) (𝓝 t) := by
      simpa using Complex.continuous_re.tendsto (t : ℂ)
    obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp
      ((ha t).eventually_analyticAt.and ((hp t).and (ht.eventually (he t))))
    refine ⟨r, hr, fun _ hz => (h hz).1, ?_, fun _ hz => (h hz).2.1⟩
    intro s hs
    simpa using (h hs).2.2
  choose r hr han hre hP using hball
  let U := ⋃ t : ℝ, ball (t : ℂ) (r t)
  have hchoose (z : ℂ) : ∃ t : ℝ, z ∈ U → z ∈ ball (t : ℂ) (r t) := by
    by_cases hz : z ∈ U
    · obtain ⟨t, ht⟩ := mem_iUnion.mp hz
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => (hz h).elim⟩
  choose i hi using hchoose
  let w := fun z => g (i z) z
  have hw (t : ℝ) {z : ℂ} (hz : z ∈ ball (t : ℂ) (r t)) : g t z = w z :=
    compatible g r b han hre hz (hi z (mem_iUnion.mpr ⟨t,hz⟩))
  have center (t : ℝ) : (t : ℂ) ∈ ball (t : ℂ) (r t) := mem_ball_self (hr t)
  refine ⟨U, w, isOpen_iUnion fun _ => isOpen_ball,
    fun t => mem_iUnion.mpr ⟨t, center t⟩, ?_, ?_, ?_⟩
  · intro z hz
    have h := hi z hz
    exact (han (i z) z h).congr
      ((eventually_mem_set.mpr (isOpen_ball.mem_nhds h)).mono fun _ h' => hw (i z) h')
  · intro t
    exact (hw t (center t)).symm.trans (hre t t (center t))
  · exact fun z hz => hP (i z) z (hi z hz)

private theorem band {U : Set ℂ} (hu : IsOpen U) (hr : ∀ t : ℝ, (t : ℂ) ∈ U)
    (K : Set ℝ) (hk : IsCompact K) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ, z.re ∈ K → |z.im| < δ → z ∈ U := by
  obtain ⟨δ, hδ, hs⟩ := (hk.image Complex.continuous_ofReal).exists_thickening_subset_open hu
    (by rintro _ ⟨t, _, rfl⟩; exact hr t)
  refine ⟨δ, hδ, fun z hz hi => hs (mem_thickening_iff.mpr
    ⟨z.re, ⟨z.re, hz, rfl⟩, ?_⟩)⟩
  rw [Complex.dist_of_re_eq (by simp), Complex.ofReal_im, dist_zero_right, Real.norm_eq_abs]
  exact hi

/- 一实变量的向量值级数逐项复化，系数范数不变。 -/
private theorem complexify {v : ℝ → G} {t : ℝ} (h : AnalyticAt ℝ v t) :
    ∃ g : ℂ → G, AnalyticAt ℂ g (t : ℂ) ∧ ∀ᶠ s : ℝ in 𝓝 t, g s = v s := by
  obtain ⟨p, hp⟩ := h
  let q : FormalMultilinearSeries ℂ ℂ G := fun n =>
    ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (p.coeff n)
  have hr : p.radius ≤ q.radius := by
    apply FormalMultilinearSeries.radius_le_of_le
    intro n
    change ‖ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (p.coeff n)‖ ≤ ‖p n‖
    rw [ContinuousMultilinearMap.norm_mkPiRing, FormalMultilinearSeries.norm_apply_eq_norm_coef]
  have hq := (q.hasFPowerSeriesOnBall (hp.radius_pos.trans_le hr)).analyticAt
  refine ⟨fun z => q.sum (z - t), ?_, ?_⟩
  · exact hq.comp_of_eq (analyticAt_id.sub analyticAt_const) (sub_self _)
  · filter_upwards [hp.eventually_hasSum_sub] with s hs
    rw [← hs.tsum_eq, FormalMultilinearSeries.sum]
    apply tsum_congr
    intro n
    rw [← Complex.ofReal_sub, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      ← Complex.ofReal_pow, FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    have hc : q.coeff n = p.coeff n := by
      change ContinuousMultilinearMap.mkPiRing ℂ (Fin n) (p.coeff n) 1 = p.coeff n
      simp [ContinuousMultilinearMap.mkPiRing_apply]
    rw [hc]
    rfl

/- 用固定实时间本征态作探针。分母在基点非零，商自动延拓本征值。
两边都是全纯的，故实轴上的本征方程在复邻域仍成立。 -/
private theorem extendPair (J : D →L[ℂ] H) (A : ℂ → D →L[ℂ] H)
    (v : ℝ → D) (E : ℝ → ℝ) (hne : ∀ t, J (v t) ≠ 0)
    (he : ∀ t : ℝ, A t (v t) = (E t : ℂ) • J (v t))
    (t : ℝ) (ha : AnalyticAt ℂ A (t : ℂ)) (hv : AnalyticAt ℝ v t) :
    ∃ g : ℂ → D × ℂ, AnalyticAt ℂ g (t : ℂ) ∧
      (∀ᶠ z in 𝓝 (t : ℂ), J (g z).1 ≠ 0 ∧ A z (g z).1 = (g z).2 • J (g z).1) ∧
      ∀ᶠ s : ℝ in 𝓝 t, g s = (v s, (E s : ℂ)) := by
  obtain ⟨u, hu, hu'⟩ := complexify hv
  let L := innerSL ℂ (J (v t))
  let d := fun z => L (J (u z))
  let e := fun z => L (A z (u z)) / d z
  have hJu : AnalyticAt ℂ (fun z => J (u z)) (t : ℂ) := (J.analyticAt _).comp hu
  have hAu : AnalyticAt ℂ (fun z => A z (u z)) (t : ℂ) :=
    ContDiffAt.analyticAt (ha.contDiffAt.clm_apply hu.contDiffAt)
  have hd : AnalyticAt ℂ d (t : ℂ) := (L.analyticAt _).comp hJu
  have hd0 : d t ≠ 0 := by
    unfold d L
    rw [hu'.self_of_nhds, innerSL_apply_apply]
    exact inner_self_ne_zero.mpr (hne t)
  have had : ∀ᶠ z in 𝓝 (t : ℂ), d z ≠ 0 := hd.continuousAt.eventually_ne hd0
  have hae : AnalyticAt ℂ e (t : ℂ) := ((L.analyticAt _).comp hAu).div hd hd0
  have he' : ∀ᶠ s : ℝ in 𝓝 t, e s = (E s : ℂ) := by
    filter_upwards [hu', (Complex.continuous_ofReal.tendsto t).eventually had] with s h h0
    apply (div_eq_iff h0).mpr
    unfold d
    rw [h, he s, map_smul, smul_eq_mul]
  have heq : ∀ᶠ z in 𝓝 (t : ℂ), A z (u z) = e z • J (u z) := by
    apply (hAu.frequently_eq_iff_eventually_eq (hae.smul hJu)).mp
    have ht : Tendsto Complex.ofReal (𝓝[≠] t) (𝓝[≠] (t : ℂ)) :=
      Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin
        (fun _ h => by simpa using h)
    apply ht.frequently
    apply Eventually.frequently
    apply Eventually.filter_mono nhdsWithin_le_nhds
    filter_upwards [hu', he'] with s h1 h2
    change A s (u s) = e s • J (u s)
    rw [h1, h2, he]
  refine ⟨fun z => (u z, e z), hu.prod hae, ?_, ?_⟩
  · filter_upwards [had, heq] with z h0 h
    refine ⟨?_, h⟩
    intro hzero
    exact h0 (by change J (u z) = 0 at hzero; unfold d; rw [hzero, map_zero])
  · filter_upwards [hu', he'] with s h1 h2
    exact Prod.ext h1 h2

/- 在实轴上，两个非正交的本征态对应相同的本征值。简单性和双线性
归一化把比例因子限制在 ±1，最后由连续性决定符号。 -/
omit [CompleteSpace D] [CompleteSpace H] in
private theorem identify (J A : D →L[ℂ] H) (B : D →L[ℂ] D →L[ℂ] ℂ)
    (v u : D) (e : ℝ) (a : ℂ) (hv : A v = (e : ℂ) • J v) (hu : A u = a • J u)
    (hb : B v v = 1) (hb' : B u u = 1) (hs : SimpleLevel J A v e)
    (hsym : ⟪J v, A u⟫_ℂ = ⟪A v, J u⟫_ℂ)
    (hover : ⟪J v, J u⟫_ℂ ≠ 0) (hplus : J u + J v ≠ 0) : u = v := by
  rw [hu, hv, inner_smul_right, inner_smul_left, Complex.conj_ofReal] at hsym
  have hae : a = (e : ℂ) := mul_right_cancel₀ hover hsym
  rw [hae] at hu
  obtain ⟨c,rfl⟩ := hs.1 u hu
  simp only [map_smul, smul_apply, smul_eq_mul, hb, mul_one] at hb'
  rcases sq_eq_one_iff.mp (show c ^ 2 = 1 by rw [sq, hb']) with hc | hc
  · rw [hc, one_smul]
  · exact (hplus (by rw [hc, neg_one_smul, map_neg, neg_add_cancel])).elim

private theorem simpleAnalytic (J : D →L[ℂ] H) (A : ℂ → D →L[ℂ] H)
    (B : D →L[ℂ] D →L[ℂ] ℂ) (v : ℝ → D) (E : ℝ → ℝ)
    (hv : Continuous (J ∘ v)) (hb : ∀ t, B (v t) (v t) = 1)
    (hne : ∀ t, J (v t) ≠ 0) (he : ∀ t : ℝ, A t (v t) = (E t : ℂ) • J (v t))
    (hs : ∀ t : ℝ, SimpleLevel J (A t) (v t) (E t))
    (hsym : ∀ (t : ℝ) u, ⟪J (v t), A t u⟫_ℂ = ⟪A t (v t), J u⟫_ℂ)
    (t : ℝ) (ha : AnalyticAt ℂ A (t : ℂ)) : AnalyticAt ℝ v t := by
  let p : ℂ × D × ℂ := (t, v t, E t)
  have hsol : equation J A B p = (0,1) :=
    Prod.ext (sub_eq_zero.mpr (he t)) (hb t)
  have hA : ContDiffAt ℂ ω A p.1 := ha.contDiffAt
  have hd : ContDiffAt ℂ ω (equation J A B) p := by
    unfold equation
    exact (((hA.comp p contDiffAt_fst).clm_apply contDiffAt_snd.fst).sub
      (contDiffAt_snd.snd.smul (J.contDiff.contDiffAt.comp p contDiffAt_snd.fst))).prodMk
      ((B.contDiff.contDiffAt.comp p contDiffAt_snd.fst).clm_apply contDiffAt_snd.fst)
  have hn : (ω : ℕ∞ω) ≠ 0 := by simp
  have hi : (fderiv ℂ (equation J A B) p ∘L
      ContinuousLinearMap.inr ℂ ℂ (D × ℂ)).IsInvertible := by
    exact regular J (A t) B (v t) (E t) (hb t) (hne t) (he t) (hs t) (hsym t) _
      (linearization J A B t (v t) (E t) (hd.differentiableAt (by simp)))
  let g := hd.implicitFunction hn hi
  let u : ℝ → D := fun s => (g s).1
  have hut : u t = v t := congrArg Prod.fst (hd.implicitFunction_apply_self hn hi)
  have hg : AnalyticAt ℂ g (t : ℂ) := (hd.contDiffAt_implicitFunction hn hi).analyticAt
  have hu : AnalyticAt ℝ u t :=
    (analyticAt_fst.comp hg).restrictScalars.comp (Complex.ofRealCLM.analyticAt _)
  have hcu : ContinuousAt (fun s => J (u s)) t := J.continuous.continuousAt.comp hu.continuousAt
  have hcv : ContinuousAt (fun s => J (v s)) t := hv.continuousAt
  have hover : ∀ᶠ s in 𝓝 t, ⟪J (v s), J (u s)⟫_ℂ ≠ 0 :=
    (hcv.inner hcu).eventually_ne (by rw [hut]; exact inner_self_ne_zero.mpr (hne t))
  have hplus : ∀ᶠ s in 𝓝 t, J (u s) + J (v s) ≠ 0 :=
    (hcu.add hcv).eventually_ne (by
      change J (u t) + J (v t) ≠ 0
      rw [hut, ← two_smul ℂ]
      exact smul_ne_zero two_ne_zero (hne t))
  have hloc : ∀ᶠ z in 𝓝 (t : ℂ), equation J A B (z,g z) = (0,1) :=
    (hd.eventually_apply_implicitFunction hn hi).mono fun _ h => h.trans hsol
  apply hu.congr
  filter_upwards [hover, hplus, (Complex.continuous_ofReal.tendsto t).eventually hloc]
    with s h1 h2 h3
  exact identify J (A s) B (v s) (u s) (E s) (g s).2 (he s)
    (sub_eq_zero.mp (congrArg Prod.fst h3)) (hb s) (congrArg Prod.snd h3)
    (hs s) (hsym s _) h1 h2

end MolecularContinuation

open MolecularContinuation

theorem OMA.solution : type_of% @OMA.S_mo_104924_c2.main := by
  intro D H _ _ _ _ _ _ M f F v E hF hreal hne he
  let A := fun z : ℂ => hamiltonian M.T M.V M.X (F z)
  have ha (t : ℝ) : AnalyticAt ℂ A (t : ℂ) := by
    unfold A hamiltonian
    apply AnalyticAt.add analyticAt_const
    apply Finset.analyticAt_fun_sum
    intro k _
    exact (hF t k).smul analyticAt_const
  have hA (t : ℝ) : A t = hamiltonian M.T M.V M.X (fun k => f t k) := by
    unfold A
    rw [show F t = fun k => (f t k : ℂ) from funext (hreal t)]
  have hev (t : ℝ) : A t (v t) = (E t : ℂ) • M.J (v t) := by rw [hA, he]
  have extend (hv : ∀ t, AnalyticAt ℝ v t) : HasContinuation M F v E := by
    obtain ⟨U,w,ho,hr,han,hres,hw⟩ := glue (fun t => (v t, (E t : ℂ)))
      (fun z y => M.J y.1 ≠ 0 ∧ A z y.1 = y.2 • M.J y.1)
      (fun t => extendPair M.J A v E hne hev t (ha t) (hv t))
    exact ⟨U, fun z => (w z).1, fun z => (w z).2, ho, hr, band ho hr,
      fun z hz => analyticAt_fst.comp (han z hz), fun z hz => analyticAt_snd.comp (han z hz),
      fun t => ⟨congrArg Prod.fst (hres t), congrArg Prod.snd (hres t)⟩, hw⟩
  refine ⟨⟨?_, extend⟩, ?_⟩
  · rintro ⟨U,ψ,ε,_,hr,_,hψ,_,heq,_⟩ t
    have hh : AnalyticAt ℝ (fun s : ℝ => ψ s) t :=
      (hψ _ (hr t)).restrictScalars.comp (Complex.ofRealCLM.analyticAt _)
    exact hh.congr (Eventually.of_forall fun s => (heq s).1)
  · rintro hv ⟨B,hb⟩ hs
    have hlevel (t : ℝ) : SimpleLevel M.J (A t) (v t) (E t) := hA t ▸ hs t
    have symm (t : ℝ) (u : D) :
        ⟪M.J (v t), A t u⟫_ℂ = ⟪A t (v t), M.J u⟫_ℂ := by
      rw [hA]
      exact M.symmetric (f t) (v t) u
    exact extend fun t => simpleAnalytic M.J A B v E hv hb hne hev hlevel symm t (ha t)
