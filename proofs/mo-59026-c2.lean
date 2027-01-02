import OMAStatements.S_mo_59026_c2

open Set AffineMap
open scoped unitInterval ContDiff Topology

namespace OMA.S_mo_59026_c2
noncomputable section

variable {U : Set ℂ} {p q : Edge} {η : Form} {f : ℂ → ℂ}

private lemma edge_period {a b : ℂ} (η : Form) (γ : Path a b) :
    period η (edge γ) = curveIntegral η γ := by
  simp only [period, edge, Finsupp.linearCombination_single, one_smul]
  exact curveIntegral_cast η γ γ.source γ.target

private lemma closed_period (ho : IsOpen U) (hη : DifferentiableOn ℝ η U) (hs : ClosedOn U η) :
    ∀ b ∈ boundaries U, period η b = 0 := by
  suffices boundaries U ≤ LinearMap.ker (period η) from fun b hb => this hb
  apply Submodule.span_le.mpr
  rintro c (⟨z, hz, rfl⟩ | ⟨p, q, H, ⟨hr, hd⟩, rfl⟩)
  · change period η (edge (Path.refl z)) = 0
    rw [edge_period, curveIntegral_refl]
  · change period η (faces H) = 0
    rw [faces, map_sub, map_add, map_add, sub_eq_zero,
      edge_period η (H.evalAt 1), edge_period η (H.evalAt 0)]
    rw [show period η (edge p) = _ from edge_period η (asPath p),
      show period η (edge q) = _ from edge_period η (asPath q)]
    apply ContinuousMap.Homotopy.curveIntegral_add_curveIntegral_eq_of_hasFDerivWithinAt
      (γ₁ := asPath p) (γ₂ := asPath q) (t := range H) (dω := fderiv ℝ η) H
    · intros
      apply mem_range_self
    · exact fun z hz => (hη.differentiableAt (ho.mem_nhds (hr hz))).hasFDerivAt.hasFDerivWithinAt
    · rw [(isCompact_range (map_continuous H)).isClosed.closure_eq]
      exact hη.continuousOn.mono hr
    · exact fun z hz u _ v _ => hs z (hr hz) u v
    · exact hd

private lemma dz_cont (hf : ContinuousOn f U) : ContinuousOn (dz f) U :=
  (ContinuousLinearMap.mul ℝ ℂ).continuous.comp_continuousOn hf

private lemma dz_deriv {F : ℂ → ℂ} {z : ℂ} :
    HasDerivAt F (f z) z ↔ HasFDerivAt F (dz f z) z := by
  have e : (ContinuousLinearMap.toSpanSingleton ℂ (f z)).restrictScalars ℝ = dz f z := by
    ext u
    change u * f z = f z * u
    exact mul_comm _ _
  rw [hasDerivAt_iff_hasFDerivAt]
  exact ⟨fun h => e ▸ h.restrictScalars ℝ, fun h => hasFDerivAt_of_restrictScalars ℝ h e⟩

private lemma cauchy (ho : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    ∀ b ∈ boundaries U, period (dz f) b = 0 := by
  have h (z : ℂ) (hz : z ∈ U) := (ContinuousLinearMap.mul ℝ ℂ).hasFDerivAt.comp z
    ((hf.differentiableAt (ho.mem_nhds hz)).hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  apply closed_period ho (fun z hz => (h z hz).differentiableAt.differentiableWithinAt)
  intro z hz u v
  rw [(h z hz).fderiv]
  change u * deriv f z * v = v * deriv f z * u
  ring

/- 把三角形视为有一条常值边的方块，检测局部原函数。 -/
private lemma triangle {s : Set ℂ} (hs : Convex ℝ s) (hU : s ⊆ U)
    (hv : ∀ b ∈ boundaries U, period η b = 0)
    {a b c : ℂ} (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) :
    curveIntegral η (Path.segment a b) + curveIntegral η (Path.segment b c) =
      curveIntegral η (Path.segment a c) := by
  let H := ContinuousMap.Homotopy.affine (Path.segment a b : Edge) (Path.segment a c)
  have sq : Square U H := by
    constructor
    · rw [range_subset_iff]
      intro x
      apply hU
      simp [H, ha, hb, hc, hs.lineMap_mem]
    · have e : EqOn (fun x : ℝ × ℝ => IccExtend zero_le_one (H.extend x.1) x.2)
          (fun x => lineMap (lineMap a b x.2) (lineMap a c x.2) x.1) (Icc 0 1) := by
        rw [Icc_prod_eq]
        rintro ⟨x, y⟩ ⟨hx, hy⟩
        lift x to I using hx
        lift y to I using hy
        simp [H]
      exact .congr (by fun_prop) e
  have h := hv (faces H) (Submodule.subset_span (Or.inr ⟨_, _, H, sq, rfl⟩))
  rw [faces, map_sub, map_add, map_add, sub_eq_zero, edge_period, edge_period,
    edge_period, edge_period] at h
  convert! h using 2
  · dsimp [H]
    exact congrArg₂ (fun x y : ℂ => curveIntegral η (Path.segment x y))
      (Path.segment a b).target.symm (Path.segment a c).target.symm
  · dsimp [H]
    have e := congrArg₂ (fun x y : ℂ => curveIntegral η (Path.segment x y))
      (Path.segment a b).source (Path.segment a c).source
    rw [e]
    simp

private lemma local_primitive (ho : IsOpen U) (hη : ContinuousOn η U)
    (hv : ∀ b ∈ boundaries U, period η b = 0) {a : ℂ} (ha : a ∈ U) :
    ∃ r > 0, ∃ F : ℂ → ℂ, ∀ b ∈ Metric.ball a r, HasFDerivAt F (η b) b := by
  obtain ⟨r, hr, hU⟩ := Metric.isOpen_iff.mp ho a ha
  refine ⟨r, hr, fun b => curveIntegral η (Path.segment a b), fun b hb => ?_⟩
  apply HasFDerivWithinAt.hasFDerivAt _ (Metric.isOpen_ball.mem_nhds hb)
  have h := HasFDerivWithinAt.curveIntegral_segment_source (convex_ball a r) (hη.mono hU) hb
  exact (h.const_add (curveIntegral η (Path.segment a b))).congr'
    (fun c hc => (triangle (convex_ball a r) hU hv (Metric.mem_ball_self hr) hb hc).symm) hb

private lemma closed_of_period (ho : IsOpen U) (hη : DifferentiableOn ℝ η U)
    (hv : ∀ b ∈ boundaries U, period η b = 0) : ClosedOn U η := by
  intro a ha
  obtain ⟨r, hr, F, hF⟩ := local_primitive ho hη.continuousOn hv ha
  exact second_derivative_symmetric_of_eventually
    (Filter.eventually_of_mem (Metric.ball_mem_nhds a hr) hF)
    (hη.differentiableAt (ho.mem_nhds ha)).hasFDerivAt

private lemma morera (ho : IsOpen U) (hf : ContinuousOn f U)
    (hv : ∀ b ∈ boundaries U, period (dz f) b = 0) : DifferentiableOn ℂ f U := by
  intro a ha
  obtain ⟨r, hr, F, hF⟩ := local_primitive ho (dz_cont hf) hv ha
  have he : Complex.IsExactOn f (Metric.ball a r) :=
    ⟨F, fun b hb => dz_deriv.mpr (hF b hb)⟩
  exact ((he.differentiableOn Metric.isOpen_ball).differentiableAt
    (Metric.ball_mem_nhds a hr)).differentiableWithinAt

private def chainsIn (U : Set ℂ) := Finsupp.supported ℂ ℂ
  {p : Edge | range p ⊆ U ∧ ContDiffOn ℝ 2 (asPath p).extend I}

private lemma edges_in {H : p.Homotopy q} (h : Square U H) :
    faces H ∈ chainsIn U := by
  have slice (e : Edge) (k : ℝ → ℝ × ℝ) (hk : ContDiff ℝ 2 k)
      (hm : MapsTo k I (Icc 0 1))
      (he : ∀ t : I, ∀ x y : I, k t = ((x : ℝ), (y : ℝ)) → e t = H (x,y)) :
      edge e ∈ chainsIn U := by
    apply Finsupp.single_mem_supported ℂ
    have hxy (t : I) : ∃ x y : I, k t = ((x : ℝ), (y : ℝ)) := by
      have ht := hm t.2
      exact ⟨⟨_, ht.1.1, ht.2.1⟩, ⟨_, ht.1.2, ht.2.2⟩, rfl⟩
    constructor
    · rintro _ ⟨t, rfl⟩
      obtain ⟨x,y,heq⟩ := hxy t
      exact h.1 ⟨(x,y), (he t x y heq).symm⟩
    · apply (h.2.comp hk.contDiffOn hm).congr
      intro t ht
      obtain ⟨x,y,heq⟩ := hxy ⟨t,ht⟩
      change k t = _ at heq
      rw [Path.extend_apply _ ht, Function.comp_apply, heq]
      change e ⟨t,ht⟩ = _
      simp [he ⟨t,ht⟩ x y heq]
  have right (t : I) : edge (H.evalAt t) ∈ chainsIn U := by
    apply slice _ (fun s => (s, (t : ℝ))) (by fun_prop)
    · exact fun _ hs => ⟨⟨hs.1,t.2.1⟩,⟨hs.2,t.2.2⟩⟩
    · intro s x y he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj he |>.imp Subtype.ext Subtype.ext
      rfl
  apply (chainsIn U).sub_mem
  · refine (chainsIn U).add_mem ?_ (right 1)
    apply slice _ (fun s => (0, s)) (by fun_prop)
    · exact fun _ hs => ⟨⟨le_rfl,hs.1⟩,⟨zero_le_one,hs.2⟩⟩
    · intro s x y he
      have hx : (0 : I) = x := Subtype.ext (Prod.mk.inj he).1
      have hy : s = y := Subtype.ext (Prod.mk.inj he).2
      rw [← hx, ← hy, H.apply_zero]
  · refine (chainsIn U).add_mem ?_ (right 0)
    apply slice _ (fun s => (1, s)) (by fun_prop)
    · exact fun _ hs => ⟨⟨zero_le_one,hs.1⟩,⟨le_rfl,hs.2⟩⟩
    · intro s x y he
      have hx : (1 : I) = x := Subtype.ext (Prod.mk.inj he).1
      have hy : s = y := Subtype.ext (Prod.mk.inj he).2
      rw [← hx, ← hy, H.apply_one]

private lemma boundary_cycle (b : Chain) (hb : b ∈ boundaries U) : Cycle U b := by
  have h : boundaries U ≤ chainsIn U := by
    apply Submodule.span_le.mpr
    rintro _ (⟨z,hz,rfl⟩ | ⟨p,q,H,hs,rfl⟩)
    · apply Finsupp.single_mem_supported ℂ
      constructor
      · exact range_subset_iff.mpr (fun _ => hz)
      · change ContDiffOn ℝ 2 (Path.refl z).extend I
        rw [Path.refl_extend]
        exact contDiffOn_const
    · exact edges_in hs
  refine ⟨fun p hp => (Finsupp.mem_supported ℂ b).mp (h hb) hp, fun F => ?_⟩
  let D := Finsupp.linearCombination ℂ (fun p : Edge => F (p 1) - F (p 0))
  suffices boundaries U ≤ LinearMap.ker D from this hb
  apply Submodule.span_le.mpr
  rintro _ (⟨z,hz,rfl⟩ | ⟨p,q,H,hs,rfl⟩)
  · change D _ = 0
    simp [D, edge]
  · change D (faces H) = 0
    simp [D, faces, edge]

private lemma exact_period {F : ℂ → ℂ} (hc : ContinuousOn η U)
    (hF : ∀ z ∈ U, HasFDerivAt F (η z) z) {c : Chain} (h : Cycle U c) :
    period η c = 0 := by
  rw [← h.2 F]
  simp only [period, Finsupp.linearCombination_apply, Finsupp.sum]
  refine Finset.sum_congr rfl fun p hp => congrArg (fun v : ℂ => c p • v) ?_
  obtain ⟨hr, hd⟩ := h.1 p hp
  let γ := asPath p
  have hm : MapsTo γ.extend I U := by
    intro t ht
    rw [Path.extend_apply γ ht]
    exact hr ⟨_,rfl⟩
  have hh : ContinuousOn F U := fun z hz => (hF z hz).continuousAt.continuousWithinAt
  have hi : CurveIntegrable η γ :=
    hc.curveIntegrable_of_contDiffOn (hd.of_le (by decide)) (fun t => hr ⟨t,rfl⟩)
  rw [curveIntegral_def]
  have e := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
    (hh.comp γ.continuous_extend.continuousOn hm) (f' := curveIntegralFun η γ) ?_ hi
  · simpa only [Function.comp_apply, γ, Path.extend_one, Path.extend_zero] using e
  · intro t ht
    rw [curveIntegralFun_def, derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
    exact (hF _ (hm (Ioo_subset_Icc_self ht))).comp_hasDerivAt t
      ((hd.differentiableOn (by decide)).differentiableAt
        (Icc_mem_nhds ht.1 ht.2)).hasDerivAt

private lemma period_sub {θ : Form} (hη : ContinuousOn η U) (hθ : ContinuousOn θ U)
    {c : Chain} (h : Cycle U c) : period (η - θ) c = period η c - period θ c := by
  simp only [period, Finsupp.linearCombination_apply, Finsupp.sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  obtain ⟨hr, hd⟩ := h.1 p hp
  rw [curveIntegral_sub, smul_sub]
  · exact hη.curveIntegrable_of_contDiffOn (hd.of_le (by decide)) (fun t => hr ⟨t,rfl⟩)
  · exact hθ.curveIntegrable_of_contDiffOn (hd.of_le (by decide)) (fun t => hr ⟨t,rfl⟩)

private lemma descent {g : ℂ → ℂ} (ho : IsOpen U) (hf : DifferentiableOn ℂ f U)
    (hg : DifferentiableOn ℂ g U) (he : Complex.IsExactOn (f - g) U)
    {c d : Chain} (hc : Cycle U c) (hcd : c - d ∈ boundaries U) :
    period (dz f) c = period (dz g) d := by
  obtain ⟨F,hF⟩ := he
  have hh := exact_period (dz_cont (hf.sub hg).continuousOn)
    (F := F) (fun z hz => dz_deriv.mp (hF z hz)) hc
  have hsub : dz (f - g) = dz f - dz g := funext fun z =>
    map_sub (ContinuousLinearMap.mul ℝ ℂ) (f z) (g z)
  rw [hsub, period_sub (dz_cont hf.continuousOn) (dz_cont hg.continuousOn) hc,
    sub_eq_zero] at hh
  have h := cauchy ho hg _ hcd
  rw [map_sub, sub_eq_zero] at h
  exact hh.trans h

/- 零延拓仍是闭形式，故在整个平面上有原函数。 -/
private lemma compact_period (hd : ContDiff ℝ ∞ η) (hk : CompactIn U η)
    (hs : ClosedOn U η) (c : Chain) (hc : Cycle U c) : period η c = 0 := by
  have h : ClosedOn univ η := by
    intro z _ u v
    by_cases hz : z ∈ U
    · exact hs z hz u v
    · rw [fderiv_of_notMem_tsupport ℝ (mt (@hk.2 z) hz)]
      rfl
  obtain ⟨F,hF⟩ := convex_univ.exists_forall_hasFDerivAt_of_fderiv_symmetric isOpen_univ
    (hd.differentiable (by simp)).differentiableOn h
  exact exact_period hd.continuous.continuousOn (fun z _ => hF z (mem_univ z)) hc

/- 穿孔平面上，取原点附近为一、远处为零的光滑函数。其微分的支撑避开原点。
   如果再有紧支撑原函数，两者的零延拓在全平面有相同微分，且在远处相等。 -/
private lemma puncture : PeriodKernelNontrivial ({0}ᶜ : Set ℂ) := by
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩
  let F := Complex.ofRealCLM ∘ b
  have hF : ContDiff ℝ ∞ F := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hK : HasCompactSupport F := b.hasCompactSupport.comp_left (map_zero Complex.ofRealCLM)
  have h1 : F =ᶠ[𝓝 (0 : ℂ)] fun _ => (1 : ℂ) := by
    filter_upwards [b.eventuallyEq_one] with z hz
    change b z = 1 at hz
    simp [F, hz]
  have h0 : (0 : ℂ) ∉ tsupport (fderiv ℝ F) := by
    rw [notMem_tsupport_iff_eventuallyEq]
    simpa using h1.fderiv (𝕜 := ℝ)
  have hD : ContDiff ℝ ∞ (fderiv ℝ F) := hF.fderiv_right (by simp)
  have hd := hF.differentiable (by simp)
  refine ⟨fderiv ℝ F, hD, ⟨hK.fderiv ℝ, ?_⟩, ?_, ?_, ?_⟩
  · intro x hx he
    exact h0 ((show x = 0 from he) ▸ hx)
  · intro z _ u v
    exact second_derivative_symmetric (fun x => (hd x).hasFDerivAt)
      ((hD.differentiable (by simp)) z).hasFDerivAt u v
  · exact fun c hc => exact_period hD.continuous.continuousOn
      (fun z _ => (hd z).hasFDerivAt) hc
  · rintro ⟨G,hG,⟨hKG,hU⟩,hder⟩
    have hG0 : (0 : ℂ) ∉ tsupport G := fun h => hU h rfl
    have he : ∀ z, fderiv ℝ G z = fderiv ℝ F z := by
      intro z
      by_cases hz : z = 0
      · subst z
        rw [fderiv_of_notMem_tsupport ℝ hG0, image_eq_zero_of_notMem_tsupport h0]
      · exact (hder z hz).fderiv
    have hex : ∃ z, z ∉ tsupport G ∪ tsupport F := by
      by_contra! h
      exact (hKG.isCompact.union hK.isCompact).ne_univ (eq_univ_of_forall h)
    obtain ⟨z,hz⟩ := hex
    have hGF := eq_of_fderiv_eq (hG.differentiable (by simp)) hd he z
      ((image_eq_zero_of_notMem_tsupport (not_or.mp hz).1).trans
        (image_eq_zero_of_notMem_tsupport (not_or.mp hz).2).symm)
    exact zero_ne_one ((image_eq_zero_of_notMem_tsupport hG0).symm.trans
      ((congrFun hGF 0).trans h1.eq_of_nhds))

/- 若积分在一维圈上为零，它经端点边界算子分解。将像上的线性泛函延拓到
   零链，再用短线段验证所得零次上链确实给出微分意义的原函数。 -/
private lemma factor_period {V W : Type} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (D : V →ₗ[ℂ] W) (L : V →ₗ[ℂ] ℂ)
    (h : ∀ v, D v = 0 → L v = 0) : ∃ A : W →ₗ[ℂ] ℂ, ∀ v, L v = A (D v) := by
  obtain ⟨s, hs⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  obtain ⟨A, hA⟩ := (L.comp s).exists_extend
  refine ⟨A, fun v => ?_⟩
  have hh : D (s (D.rangeRestrict v)) = D v :=
    congrArg Subtype.val (LinearMap.congr_fun hs (D.rangeRestrict v))
  have hz := h (v - s (D.rangeRestrict v)) (by rw [map_sub, hh, sub_self])
  rw [map_sub, sub_eq_zero] at hz
  exact hz.trans (LinearMap.congr_fun hA (D.rangeRestrict v)).symm

private lemma primitive_of_period (ho : IsOpen U) (hη : ContinuousOn η U)
    (hv : ∀ c, Cycle U c → period η c = 0) :
    ∃ F : ℂ → ℂ, ∀ z ∈ U, HasFDerivAt F (η z) z := by
  let D : Chain →ₗ[ℂ] (ℂ →₀ ℂ) := Finsupp.linearCombination ℂ fun p : Edge =>
    Finsupp.single (p 1) 1 - Finsupp.single (p 0) 1
  let S := chainsIn U
  have hker : ∀ v : S, D v = 0 → period η v = 0 := by
    intro v h
    apply hv
    refine ⟨fun p hp => (Finsupp.mem_supported ℂ v.val).mp v.property hp, fun F => ?_⟩
    have e : Finsupp.linearCombination ℂ (fun p : Edge => F (p 1) - F (p 0)) =
        (Finsupp.linearCombination ℂ F).comp D := by
      apply Finsupp.lhom_ext
      intro p a
      simp [D]
    rw [e, LinearMap.comp_apply, h, map_zero]
  obtain ⟨A,hA⟩ := factor_period (D.comp S.subtype) ((period η).comp S.subtype) hker
  let F := fun z : ℂ => A (Finsupp.single z 1)
  refine ⟨F, fun a ha => ?_⟩
  obtain ⟨r,hr,hU⟩ := Metric.isOpen_iff.mp ho a ha
  have hm := Metric.mem_ball_self (x := a) hr
  have he : (fun b => F a + curveIntegral η (Path.segment a b)) =ᶠ[𝓝 a] F := by
    filter_upwards [Metric.ball_mem_nhds a hr] with b hb
    have hc : edge (Path.segment a b) ∈ S := by
      apply Finsupp.single_mem_supported ℂ
      constructor
      · change range (Path.segment a b) ⊆ U
        rw [Path.range_segment]
        exact ((convex_ball a r).segment_subset hm hb).trans hU
      · change ContDiffOn ℝ 2 (Path.segment a b).extend I
        exact ContDiffOn.congr (by fun_prop) (Path.eqOn_extend_segment a b)
    have h : period η (edge (Path.segment a b)) = A (D (edge (Path.segment a b))) :=
      hA ⟨_,hc⟩
    rw [edge_period] at h
    change F a + curveIntegral η (Path.segment a b) = F b
    rw [h]
    simp [D, edge, F, Path.source, Path.target]
  apply he.hasFDerivAt_iff.mp
  exact ((HasFDerivWithinAt.curveIntegral_segment_source (convex_ball a r)
    (hη.mono hU) hm).hasFDerivAt (Metric.ball_mem_nhds a hr)).const_add (F a)

end
end OMA.S_mo_59026_c2

open OMA.S_mo_59026_c2

theorem OMA.solution : type_of% @OMA.S_mo_59026_c2.main := by
  constructor
  · intro U ho _
    exact ⟨boundary_cycle, fun _ hη => ⟨closed_period ho hη, closed_of_period ho hη⟩,
      fun _ hη => ⟨fun ⟨_,hF⟩ _ hc => exact_period hη hF hc, primitive_of_period ho hη⟩,
      fun _ => compact_period,
      fun _ hf => ⟨cauchy ho, morera ho hf⟩,
      fun _ _ hf hg he _ _ hc _ hcd => descent ho hf hg he hc hcd⟩
  · exact ⟨{0}ᶜ, isClosed_singleton.isOpen_compl,
      isConnected_compl_singleton_of_one_lt_rank (by rw [Complex.rank_real_complex]; norm_num) _,
      puncture⟩
