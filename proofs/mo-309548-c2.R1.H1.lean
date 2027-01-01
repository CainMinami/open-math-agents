import OMAReductions.R_mo_309548_c2_R1

-- Credit: @sashaMSU
-- Credit: @para1lel for the reduction and the ray continuity argument.
open scoped Manifold ContDiff Topology NNReal
open Filter Set Metric

namespace RayFlow

variable {A B P : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [TopologicalSpace B] [T2Space B] [TopologicalSpace P]

-- While a chart solution remains in the coordinate patch, local uniqueness
-- propagates equality with a given continuous curve to the whole interval.
private theorem follow (c : OpenPartialHomeomorph B A) (v : A → A)
    (γ : ℝ → B) (hγ : Continuous γ)
    (hd : ∀ t, γ t ∈ c.source → HasDerivAt (c ∘ γ) (v (c (γ t))) t)
    (α : ℝ → A) {b : ℝ} (hb : 0 ≤ b)
    (hα : ∀ t ∈ Icc 0 b, α t ∈ c.target ∧ ContDiffAt ℝ 1 v (α t) ∧
      ∀ᶠ u in 𝓝 t, HasDerivAt α (v (α u)) u)
    (h0 : γ 0 = c.symm (α 0)) : γ b = c.symm (α b) := by
  have ha (t) (ht : t ∈ Icc 0 b) : ContinuousAt α t :=
    (hα t ht).2.2.self_of_nhds.continuousAt
  have hclosed : IsClosed ({t | γ t = c.symm (α t)} ∩ Icc 0 b) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_eq hγ.continuousOn
      (show ContinuousOn (c.symm ∘ α) (Icc 0 b) from fun t ht =>
        ((c.symm.continuousAt (hα t ht).1).comp (ha t ht)).continuousWithinAt)
  apply hclosed.mem_of_ge_of_forall_exists_gt h0 hb
  rintro t ⟨(he : γ t = c.symm (α t)), ht⟩
  have ht' := Ico_subset_Icc_self ht
  obtain ⟨hm, hv, hsol⟩ := hα t ht'
  have hg : γ t ∈ c.source := he.symm ▸ c.map_target hm
  have heq : (c ∘ γ) t = α t := by simp only [Function.comp_apply, he, c.right_inv hm]
  obtain ⟨K,s,hs,hK⟩ := hv.exists_lipschitzOnWith
  have htend : Tendsto (c ∘ γ) (𝓝 t) (𝓝 (α t)) := heq ▸
    (c.continuousAt hg).comp (hγ.continuousAt (x := t))
  have hl : ∀ᶠ u in 𝓝 t, γ u ∈ c.source := hγ.continuousAt (c.open_source.mem_nhds hg)
  have hevent : (c ∘ γ) =ᶠ[𝓝 t] α := by
    refine ODE_solution_unique_of_eventually (v := fun _ => v) (s := fun _ => s)
      (Eventually.of_forall fun _ => hK) ?_ ?_ heq
    · exact (hl.mono hd).and (htend hs)
    · exact hsol.and (ha t ht' hs)
  obtain ⟨u, ⟨hu,hu'⟩, htu, hub⟩ := (((hevent.and hl).filter_mono nhdsWithin_le_nhds).and
    (show ∀ᶠ u in 𝓝[>] t, u ∈ Ioc t b from Ioc_mem_nhdsGT ht.2)).exists
  refine ⟨u, ?_, htu, hub⟩
  change γ u = c.symm (α u)
  rw [← hu]
  exact (c.left_inv hu').symm

private theorem smallTime [CompleteSpace A] (c : OpenPartialHomeomorph B A) (v : A → A)
    (γ : P → ℝ → B) (hγ : ∀ p, Continuous (γ p))
    (hd : ∀ p t, γ p t ∈ c.source → HasDerivAt (c ∘ γ p) (v (c (γ p t))) t)
    (p : P) (h0 : ContinuousAt (fun q => γ q 0) p) (hm : γ p 0 ∈ c.source)
    (hv : ContDiffAt ℝ 1 v (c (γ p 0))) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ContinuousAt (fun q => γ q t) p := by
  let x (q : P) := c (γ q 0)
  have hx : ContinuousAt x p := (c.continuousAt hm).comp (f := fun q => γ q 0) h0
  obtain ⟨ε,hε,a,r,L,K,hr,hpic⟩ := IsPicardLindelof.of_contDiffAt_one hv
  obtain ⟨α,hα,hc⟩ := (hpic 0).exists_forall_mem_closedBall_eq_hasDerivWithinAt_continuousOn
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hball : closedBall (x p) (r : ℝ) ∈ 𝓝 (x p) := closedBall_mem_nhds _ hr'
  have hi : Icc (0-ε) (0+ε) ∈ 𝓝 (0 : ℝ) := Icc_mem_nhds (by linarith) (by linarith)
  have ha : ContinuousAt α (x p,0) := hc.continuousAt (prod_mem_nhds hball hi)
  have hbase : α (x p,0) = x p := (hα _ (mem_of_mem_nhds hball)).1
  have htend : Tendsto α (𝓝 (x p,0)) (𝓝 (x p)) := by
    convert ha.tendsto using 1
    exact congrArg nhds hbase.symm
  have hgood : ∀ᶠ z : A × ℝ in 𝓝 (x p,0), α z ∈ c.target ∧ ContDiffAt ℝ 1 v (α z) :=
    (htend.eventually (show ∀ᶠ z in 𝓝 (x p), z ∈ c.target from
      c.open_target.mem_nhds (c.map_source hm))).and
      (htend.eventually (hv.eventually (by simp)))
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp hgood
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hV
    (Ioo_mem_nhds (by linarith : 0-ε < 0) (by linarith : 0 < 0+ε)))
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have hseg (u) (hu : u ∈ Icc 0 t) : u ∈ V ∧ u ∈ Ioo (0-ε) (0+ε) := by
    apply hsub
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    exact hu.2.trans_lt ht.2
  have ht' := (hseg t (right_mem_Icc.mpr ht.1.le)).2
  have hcont : ContinuousAt (fun q => α (x q,t)) p :=
    (hc.continuousAt (prod_mem_nhds hball (Icc_mem_nhds ht'.1 ht'.2))).comp (f := fun q => (x q,t))
      (hx.prodMk_nhds continuousAt_const)
  have hmem : α (x p,t) ∈ c.target :=
    (hUV (show (x p,t) ∈ U ×ˢ V from ⟨mem_of_mem_nhds hU,
      (hseg t (right_mem_Icc.mpr ht.1.le)).1⟩)).1
  apply ((c.symm.continuousAt hmem).comp (f := fun q => α (x q,t)) hcont).congr
  filter_upwards [hx hU, hx hball, h0 (c.open_source.mem_nhds hm)] with q hq hq' hq0
  symm
  apply follow c v (γ q) (hγ q) (hd q) (fun u => α (x q,u)) ht.1.le
  · intro u hu
    obtain ⟨huV,hui⟩ := hseg u hu
    obtain ⟨h1,h2⟩ := hUV (show (x q,u) ∈ U ×ˢ V from ⟨hq, huV⟩)
    refine ⟨h1,h2,?_⟩
    filter_upwards [Ioo_mem_nhds hui.1 hui.2] with w hw
    exact ((hα _ hq').2 w (Ioo_subset_Icc_self hw)).hasDerivAt (Icc_mem_nhds hw.1 hw.2)
  · have hb : α (x q,0) = x q := (hα _ hq').1
    rw [hb]
    exact (c.left_inv hq0).symm

end RayFlow

namespace RayFlow

variable {E G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group G] [TopologicalSpace G] [ChartedSpace E G]

variable (f : E → G)
  

private theorem at_zero
    (hf : ∀ X : E, (∀ s t : ℝ, f ((s + t) • X) = f (s • X) * f (t • X)) ∧
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => f (t • X)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight X))
    : f 0 = 1 := by
  have h := (hf 0).1 0 0
  simp only [add_zero, zero_smul] at h
  exact mul_left_cancel (h.symm.trans (mul_one (f 0)).symm)

private theorem initial
    (hf : ∀ X : E, (∀ s t : ℝ, f ((s + t) • X) = f (s • X) * f (t • X)) ∧
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => f (t • X)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight X))
    (X : E) : HasDerivAt (fun t : ℝ => (chartAt E (1 : G)) (f (t • X))) X 0 := by
  have h := (hf X).2.2
  rw [hasDerivAt_iff_hasFDerivAt]
  simp only [writtenInExtChartAt, zero_smul, at_zero f hf, modelWithCornersSelf_coe,
    range_id] at h
  exact h.hasFDerivAt univ_mem

variable [LieGroup 𝓘(ℝ, E) ∞ G]

private theorem mul_smooth (g : G) (hg : g ∈ (chartAt E (1 : G)).source) :
    ContDiffAt ℝ 2 (fun z : E × E => (chartAt E (1 : G)) ((chartAt E (1 : G)).symm z.1 * (chartAt E (1 : G)).symm z.2)) ((chartAt E (1 : G)) g, (chartAt E (1 : G)) 1) := by
  have invchart (x : G) (hx : x ∈ (chartAt E (1 : G)).source) :
      ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (chartAt E (1 : G)).symm ((chartAt E (1 : G)) x) := by
    have hu : (chartAt E (1 : G)).target ∈ 𝓝 ((chartAt E (1 : G)) x) := (chartAt E (1 : G)).open_target.mem_nhds ((chartAt E (1 : G)).map_source hx)
    apply (contMDiffOn_extChartAt_symm (I := 𝓘(ℝ, E)) (n := 2) (1 : G)).contMDiffAt
    simpa only [extChartAt_target, ModelWithCorners.image_eq, modelWithCornersSelf_coe,
      range_id, inter_univ] using! hu
  have h1 := mem_chart_source E (1 : G)
  have hc : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) 2 (chartAt E (1 : G)) ((chartAt E (1 : G)).symm ((chartAt E (1 : G)) g) * (chartAt E (1 : G)).symm ((chartAt E (1 : G)) 1)) := by
    rw [(chartAt E (1 : G)).left_inv hg, (chartAt E (1 : G)).left_inv h1, mul_one]
    exact contMDiffAt_extChartAt' (I := 𝓘(ℝ, E)) hg
  apply ContMDiffAt.contDiffAt
  have hfst : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E) 2 Prod.fst ((chartAt E (1 : G)) g, (chartAt E (1 : G)) 1) :=
    contDiff_fst.contDiffAt.contMDiffAt
  have hsnd : ContMDiffAt 𝓘(ℝ, E × E) 𝓘(ℝ, E) 2 Prod.snd ((chartAt E (1 : G)) g, (chartAt E (1 : G)) 1) :=
    contDiff_snd.contDiffAt.contMDiffAt
  exact hc.comp (f := fun z : E × E => (chartAt E (1 : G)).symm z.1 * (chartAt E (1 : G)).symm z.2) _
    (((invchart g hg).comp (f := Prod.fst) ((chartAt E (1 : G)) g, (chartAt E (1 : G)) 1) hfst).mul
      ((invchart 1 h1).comp (f := Prod.snd) ((chartAt E (1 : G)) g, (chartAt E (1 : G)) 1) hsnd))

private theorem ray_cont
    (hf : ∀ X : E, (∀ s t : ℝ, f ((s + t) • X) = f (s • X) * f (t • X)) ∧
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => f (t • X)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight X))
    (X : E) : Continuous (fun t : ℝ => f (t • X)) := by
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := 𝓘(ℝ, E)) (n := ∞)
  rw [continuous_iff_continuousAt]
  intro t
  have ht : ContinuousAt (fun u : ℝ => f (u • X)) (t - t) := by
    rw [sub_self]
    exact (hf X).2.continuousAt
  have h : ContinuousAt (fun u : ℝ => f (t • X) * f ((u-t) • X)) t :=
    continuousAt_const.mul (ht.comp (f := fun u => u-t) (continuousAt_id.sub continuousAt_const))
  apply h.congr
  exact Eventually.of_forall fun u => by
    dsimp
    rw [← (hf X).1, add_comm, sub_add_cancel]

-- In coordinates the velocity is D₂m(z,e) X, with m the local product.
-- Keep X as a constant second coordinate of an autonomous ODE.
private theorem local_ray
    (hf : ∀ X : E, (∀ s t : ℝ, f ((s + t) • X) = f (s • X) * f (t • X)) ∧
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => f (t • X)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight X))
    [FiniteDimensional ℝ E] [T2Space G] (X : E) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ContinuousAt (fun Y => f (t • Y)) X := by
  let c := (chartAt E (1 : G)).prod (OpenPartialHomeomorph.refl E)
  let m := fun z : E × E => (chartAt E (1 : G)) ((chartAt E (1 : G)).symm z.1 * (chartAt E (1 : G)).symm z.2)
  let v : E × E → E × E := fun z => (fderiv ℝ m (z.1, (chartAt E (1 : G)) 1) (0, z.2), 0)
  let γ : E → ℝ → G × E := fun Y t => (f (t • Y),Y)
  have hc (Y : E) : Continuous (γ Y) := (ray_cont f hf Y).prodMk continuous_const
  have h1 := mem_chart_source E (1 : G)
  have hm : γ X 0 ∈ c.source := by
    change f ((0 : ℝ) • X) ∈ (chartAt E (1 : G)).source ∧ X ∈ (Set.univ : Set E)
    simp only [zero_smul, at_zero f hf]
    exact ⟨h1, mem_univ _⟩
  have h0 : ContinuousAt (fun Y => γ Y 0) X := by
    simp only [γ, zero_smul]
    exact continuousAt_const.prodMk_nhds continuousAt_id
  have hv : ContDiffAt ℝ 1 v (c (γ X 0)) := by
    change ContDiffAt ℝ 1 v ((chartAt E (1 : G)) (f ((0 : ℝ) • X)), X)
    rw [zero_smul, at_zero f hf]
    have d : ContDiffAt ℝ 1 (fderiv ℝ m) ((chartAt E (1 : G)) 1, (chartAt E (1 : G)) 1) :=
      (mul_smooth 1 h1).fderiv_right (by norm_num)
    have h : ContDiffAt ℝ 1 (fun z : E × E => fderiv ℝ m (z.1, (chartAt E (1 : G)) 1)) ((chartAt E (1 : G)) 1, X) :=
      d.comp (f := fun z : E × E => (z.1, (chartAt E (1 : G)) 1)) _ (by fun_prop)
    exact (h.clm_apply (g := fun z => (0,z.2)) (by fun_prop)).prodMk
      (show ContDiffAt ℝ 1 (fun _ : E × E => (0 : E)) ((chartAt E (1 : G)) 1, X) from contDiffAt_const)
  have hd (Y : E) (t : ℝ) (ht : γ Y t ∈ c.source) :
      HasDerivAt (c ∘ γ Y) (v (c (γ Y t))) t := by
    have hg : f (t • Y) ∈ (chartAt E (1 : G)).source := ht.1
    have d : HasDerivAt (fun u : ℝ => (chartAt E (1 : G)) (f (u • Y))) Y (t-t) := by
      rw [sub_self]
      exact initial f hf Y
    let l := fun u : ℝ => ((chartAt E (1 : G)) (f (t • Y)), (chartAt E (1 : G)) (f ((u-t) • Y)))
    have dl : HasDerivAt l (0,Y) t := (hasDerivAt_const _ _).prodMk (d.comp_sub_const t t)
    have dm : DifferentiableAt ℝ m (l t) := by
      simp only [l, sub_self, zero_smul, at_zero f hf]
      exact (mul_smooth _ hg).differentiableAt (by norm_num)
    have dh := dm.hasFDerivAt.comp_hasDerivAt t dl
    have he : (m ∘ l) =ᶠ[𝓝 t] (fun u : ℝ => (chartAt E (1 : G)) (f (u • Y))) := by
      have hh : ContinuousAt (fun u : ℝ => f ((u-t) • Y)) t :=
        ((ray_cont f hf Y).comp (continuous_id.sub continuous_const)).continuousAt
      have hs : f ((t-t) • Y) ∈ (chartAt E (1 : G)).source := by
        rwa [sub_self, zero_smul, at_zero f hf]
      filter_upwards [hh ((chartAt E (1 : G)).open_source.mem_nhds hs)] with u hu
      change f ((u-t) • Y) ∈ (chartAt E (1 : G)).source at hu
      simp only [m, l, Function.comp_apply, (chartAt E (1 : G)).left_inv hg, (chartAt E (1 : G)).left_inv hu,
        ← (hf Y).1, add_comm t (u-t), sub_add_cancel]
    have dl0 : l t = ((chartAt E (1 : G)) (f (t • Y)), (chartAt E (1 : G)) 1) := by simp [l, at_zero f hf]
    rw [dl0] at dh
    exact (dh.congr_of_eventuallyEq he.symm).prodMk (hasDerivAt_const t Y)
  filter_upwards [smallTime c v γ hc hd X h0 hm hv] with t ht
  exact ht.fst

end RayFlow

theorem OMA.solution : OMA.R_mo_309548_c2_R1.H1 := by
  intro E _ _ _ G _ _ _ _ _ _ _ f hf
  let _ : IsTopologicalGroup G := topologicalGroup_of_lieGroup (I := 𝓘(ℝ, E)) (n := ∞)
  rw [continuous_iff_continuousAt]
  intro X
  have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_natCast_atTop_atTop.inv_tendsto_atTop, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn
    change 0 < (n : ℝ)⁻¹
    exact inv_pos.mpr (by exact_mod_cast hn)
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (ht.eventually (RayFlow.local_ray f hf X))).exists
  have power (Y : E) (k : ℕ) : f (((k : ℝ) * (n : ℝ)⁻¹) • Y) =
      f ((n : ℝ)⁻¹ • Y) ^ k := by
    induction k with
    | zero => simp [RayFlow.at_zero f hf]
    | succ k ih => rw [Nat.cast_succ, add_mul, one_mul, (hf Y).1, ih, pow_succ]
  apply (h.pow n).congr
  exact Eventually.of_forall fun Y => by
    simpa only [mul_inv_cancel₀ (by positivity : (n : ℝ) ≠ 0), one_smul] using! (power Y n).symm
