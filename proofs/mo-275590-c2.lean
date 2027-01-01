import OMAStatements.S_mo_275590_c2

open OMA.S_mo_275590_c2 Set Filter MeasureTheory Manifold Bundle
open scoped Topology ContDiff NNReal

noncomputable section

private abbrev period := AddSubgroup.zmultiples (2 : ℂ)

private abbrev wrap : ℂ → ℂ ⧸ period := QuotientAddGroup.mk

private theorem coverDist (x y : ℂ) :
    dist (wrap x) (wrap y) = Metric.infDist x (wrap ⁻¹' {wrap y}) := by
  have hset : (fun z : ℂ ↦ z - y) '' (wrap ⁻¹' {wrap y}) = (period : Set ℂ) := by
    ext z
    constructor
    · rintro ⟨u, hu, rfl⟩
      change wrap u = wrap y at hu
      change u - y ∈ period
      rw [sub_eq_neg_add]
      exact QuotientAddGroup.eq.mp hu.symm
    · intro hz
      refine ⟨z + y, ?_, add_sub_cancel_right _ _⟩
      change wrap (z + y) = wrap y
      symm
      apply QuotientAddGroup.eq.mpr
      rwa [add_comm z y, neg_add_cancel_left]
  have hi : Isometry (fun z : ℂ ↦ z - y) := (IsometryEquiv.subRight y).isometry
  rw [← Metric.infDist_image hi (x := x), hset, dist_eq_norm]
  exact (QuotientAddGroup.mk_sub period x y) ▸ QuotientAddGroup.norm_mk (S := period) (x - y)

private theorem smoothDeck (g : period) :
    Isometry (fun x : ℂ ↦ g +ᵥ x) ∧
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun x : ℂ ↦ g +ᵥ x) := by
  change Isometry (fun x : ℂ ↦ (g : ℂ) + x) ∧
    ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun x : ℂ ↦ (g : ℂ) + x)
  exact ⟨(IsometryEquiv.addLeft (g : ℂ)).isometry,
    contMDiff_iff_contDiff.mpr (contDiff_const.add contDiff_id)⟩

/- 在基本带内，零点是原点的最近提升之一。 -/
private theorem strip {z : ℂ} (hl : -1 ≤ z.re) (hr : z.re ≤ 1) :
    ‖wrap z‖ = ‖z‖ := by
  refine le_antisymm QuotientAddGroup.norm_mk_le_norm ?_
  rw [wrap, QuotientAddGroup.norm_mk, Metric.le_infDist ⟨0, period.zero_mem⟩]
  intro w hw
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hw
  rw [dist_eq_norm]
  have hh : ‖z‖ ^ 2 ≤ ‖z - k • (2 : ℂ)‖ ^ 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      zsmul_eq_mul, Complex.mul_re, Complex.mul_im]
    norm_num
    rcases lt_trichotomy k 0 with h | h | h
    · have hk : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith [mul_nonneg_of_nonpos_of_nonpos (show (k : ℝ) ≤ 0 by linarith)
        (show (k : ℝ) - z.re ≤ 0 by linarith)]
    · subst k
      simp
    · have hk : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ k by linarith)
        (show 0 ≤ (k : ℝ) - z.re by linarith)]
  exact le_of_sq_le_sq hh (norm_nonneg _)

private theorem localDist (x : ℂ) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, dist (wrap y) (wrap z) = dist y z := by
  refine ⟨Metric.ball x (1 / 2), Metric.ball_mem_nhds _ (by norm_num), ?_⟩
  intro y hy z hz
  have h : ‖y - z‖ < 1 := by
    rw [← dist_eq_norm]
    linarith [Metric.mem_ball.mp hy, Metric.mem_ball.mp hz, dist_triangle_right y z x]
  have hr := abs_lt.mp ((Complex.abs_re_le_norm (y - z)).trans_lt h)
  rw [dist_eq_norm, dist_eq_norm]
  exact (QuotientAddGroup.mk_sub period y z) ▸ strip hr.1.le hr.2.le

/- 球面在接缝的上半部分由两条单侧圆弧拼成。 -/
private def arc (t a s : ℝ) : ℂ :=
  (1 + a * s) • (1 : ℂ) + Real.sqrt (t^2 - (1 - s)^2) • Complex.I

private theorem arcDeriv (t a : ℝ) (ht : 1 < t) :
    HasDerivAt (arc t a)
      (a • (1 : ℂ) + (1 / Real.sqrt (t^2 - 1)) • Complex.I) 0 := by
  have h : HasDerivAt (fun s : ℝ ↦ 1 + a * s) a 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul a).const_add 1
  have h' : HasDerivAt (fun s : ℝ ↦ Real.sqrt (t^2 - (1 - s)^2))
      (1 / Real.sqrt (t^2 - 1)) 0 := by
    have hd := ((((hasDerivAt_id' (0 : ℝ)).const_sub 1).pow 2).const_sub (t^2)).sqrt
      (by norm_num; nlinarith)
    convert hd using 1 <;> norm_num [Pi.pow_apply]
    ring
  exact (h.smul_const (1 : ℂ)).add (h'.smul_const Complex.I)

private theorem arcSphere {t s : ℝ} (ht : 1 < t) (hs : s ∈ Icc 0 1) :
    dist (0 : ℂ ⧸ period) (wrap (arc t (-1) s)) = t ∧
    dist (0 : ℂ ⧸ period) (wrap (arc t 1 s)) = t := by
  have hsq : Real.sqrt (t^2 - (1 - s)^2) ^ 2 = t^2 - (1 - s)^2 :=
    Real.sq_sqrt (by nlinarith [hs.1, hs.2])
  have point (z : ℂ) (hre : z.re = 1 - s ∨ z.re = -(1 - s))
      (him : z.im = Real.sqrt (t^2 - (1 - s)^2)) :
      dist (0 : ℂ ⧸ period) (wrap z) = t := by
    have hz : ‖z‖ ^ 2 = t^2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, him]
      rcases hre with h | h <;> rw [h] <;> nlinarith
    rw [dist_zero_left, strip (by rcases hre with h | h <;> linarith [hs.1, hs.2])
      (by rcases hre with h | h <;> linarith [hs.1, hs.2])]
    nlinarith [norm_nonneg z]
  constructor
  · refine point _ (Or.inl ?_) ?_
    · simp [arc, sub_eq_add_neg]
    · simp [arc]
  · have hw : wrap (arc t 1 s) = wrap (arc t 1 s - 2) := by
      symm
      apply QuotientAddGroup.eq.mpr
      rw [neg_sub, sub_add_cancel]
      exact AddSubgroup.mem_zmultiples _
    rw [hw]
    refine point _ (Or.inr ?_) ?_
    · simp [arc]
      ring
    · simp [arc]

/- 若一条单侧弧落在零集上，其切向量必被微分消去。 -/
private theorem kills {c : ℝ → ℂ} {x v : ℂ} {F : ℂ → ℝ} {U : Set ℂ}
    (hU : U ∈ 𝓝 x) (hd : DifferentiableAt ℝ F x)
    (hc : HasDerivAt c v 0) (h0 : c 0 = x)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, c s ∈ U → F (c s) = 0) :
    fderiv ℝ F x v = 0 := by
  have hcU : ∀ᶠ s in 𝓝 (0 : ℝ), c s ∈ U :=
    hc.continuousAt (h0.symm ▸ hU)
  have heq : F ∘ c =ᶠ[𝓝[Ici (0 : ℝ)] 0] (fun _ ↦ (0 : ℝ)) := by
    filter_upwards [self_mem_nhdsWithin, hcU.filter_mono nhdsWithin_le_nhds,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with s hs hu hs'
    exact h s ⟨hs, le_of_lt hs'⟩ hu
  have hz : HasDerivWithinAt (F ∘ c) 0 (Ici (0 : ℝ)) 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).hasDerivWithinAt.congr_of_eventuallyEq heq
      (h 0 ⟨le_rfl, zero_le_one⟩ hcU.self_of_nhds)
  have hd' := hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 hc h0.symm
  exact (hd'.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ici _)).symm.trans
    (hz.derivWithin (uniqueDiffWithinAt_Ici _))

private theorem corner {t : ℝ} (ht : 1 < t) :
    ¬ C11Hypersurface ℂ {z : ℂ | dist (0 : ℂ ⧸ period) (wrap z) = t} := by
  intro hs
  let x := arc t (-1) 0
  have hx : dist (0 : ℂ ⧸ period) (wrap x) = t :=
    (arcSphere ht (show (0 : ℝ) ∈ Icc 0 1 from ⟨le_rfl, zero_le_one⟩)).1
  obtain ⟨F, U, _, hU, hF, _, hne, hloc⟩ := hs x hx
  change U ∈ 𝓝 x at hU
  change fderiv ℝ F x ≠ 0 at hne
  change ∀ z ∈ U, dist (0 : ℂ ⧸ period) (wrap z) = t ↔ F z = 0 at hloc
  have hd := (hF.contDiffAt hU).differentiableAt one_ne_zero
  have hm := kills hU hd (arcDeriv t (-1) ht) rfl
    (fun s hs hu ↦ (hloc _ hu).mp (arcSphere ht hs).1)
  have hp := kills hU hd (arcDeriv t 1 ht) (by simp [x, arc])
    (fun s hs hu ↦ (hloc _ hu).mp (arcSphere ht hs).2)
  simp only [map_add, map_smul, smul_eq_mul] at hm hp
  have h1 : fderiv ℝ F x 1 = 0 := by linarith
  have ha : 1 / Real.sqrt (t^2 - 1) ≠ 0 :=
    one_div_ne_zero (Real.sqrt_pos.2 (by nlinarith)).ne'
  have hi : fderiv ℝ F x Complex.I = 0 :=
    (mul_eq_zero.mp (show 1 / Real.sqrt (t^2 - 1) * fderiv ℝ F x Complex.I = 0 by
      linarith)).resolve_left ha
  apply hne
  ext z
  have hz : z = z.re • (1 : ℂ) + z.im • Complex.I := by
    apply Complex.ext <;> simp
  change fderiv ℝ F x z = 0
  rw [hz, map_add, map_smul, map_smul, h1, hi]
  simp

private theorem cylinder : ¬ GeneralAssertion := by
  intro H
  have hq : IsAddQuotientCoveringMap wrap period :=
    period.isAddQuotientCoveringMap_of_comm ⟨NormedSpace.discreteTopology_zmultiples (2 : ℂ)⟩
  have he := H ℂ ℂ (ℂ ⧸ period) wrap period hq smoothDeck localDist coverDist 0
  have hnull : volume (Ioi (1 : ℝ)) = 0 :=
    measure_mono_null (fun _ ht ↦ corner ht) (ae_iff.mp he)
  exact (isOpen_Ioi.measure_pos volume (show (Ioi (1 : ℝ)).Nonempty from nonempty_Ioi)).ne' hnull

/- 正面结论取平方范数减去半径平方作为局部定义函数。 -/
private theorem radial {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {M : Type} [MetricSpace M] [ChartedSpace E M]
    {p : M} (h : RadialCoordinates E p) : AlmostAllSpheres E id p := by
  obtain ⟨D, hD, hcoord⟩ := h
  filter_upwards [(hD.insert 0).ae_notMem volume] with t ht
  obtain ⟨ht0, htD⟩ : t ≠ 0 ∧ t ∉ D := by simpa using ht
  intro x hx
  change dist p x = t at hx
  have htpos : 0 < t := lt_of_le_of_ne (hx ▸ dist_nonneg) (Ne.symm ht0)
  let u := chartAt E x x
  obtain ⟨v, hv, hsurj, heq⟩ := hcoord x (by rwa [hx])
  have hvu : ‖v u‖ = t := by
    have he := heq.self_of_nhds
    rw [(chartAt E x).left_inv (mem_chart_source E x), hx] at he
    exact he.symm
  let F : E → ℝ := fun y ↦ ‖v y‖ ^ 2 - t^2
  have hF : ContDiffAt ℝ 2 F u := (hv.norm_sq ℝ).sub contDiffAt_const
  obtain ⟨U, hU, hFU⟩ := hF.contDiffOn (m := 1) (by norm_num) (by simp)
  have hDF : ContDiffAt ℝ 1 (fderiv ℝ F) u := hF.fderiv_right (by norm_num)
  obtain ⟨K, V, hV, hFV⟩ := hDF.exists_lipschitzOnWith
  let W := {y | dist p ((chartAt E x).symm y) = ‖v y‖}
  refine ⟨F, U ∩ V ∩ W, K, inter_mem (inter_mem hU hV) heq,
    hFU.mono (fun _ hy ↦ hy.1.1), hFV.mono (fun _ hy ↦ hy.1.2), ?_, ?_⟩
  · obtain ⟨w, hw⟩ := hsurj (v u)
    have hd : fderiv ℝ F u = 2 • (innerSL ℝ (v u)).comp (fderiv ℝ v u) :=
      ((hv.differentiableAt (by norm_num)).hasFDerivAt.norm_sq.sub_const (t^2)).fderiv
    intro hzero
    have hval := DFunLike.congr_fun (hd.symm.trans hzero) w
    change fderiv ℝ v u w = v u at hw
    simp [hw, hvu, ht0] at hval
  · intro y hy
    change dist p ((chartAt E x).symm y) = t ↔ ‖v y‖ ^ 2 - t^2 = 0
    rw [show dist p ((chartAt E x).symm y) = ‖v y‖ from hy.2]
    constructor
    · intro e
      rw [e, sub_self]
    · intro e
      nlinarith [norm_nonneg (v y)]

theorem OMA.solution : type_of% @OMA.S_mo_275590_c2.main := by
  refine ⟨cylinder, ?_⟩
  intro E _ _ _ _ M _ _ _ _ _ _ _ p hp
  exact radial hp
