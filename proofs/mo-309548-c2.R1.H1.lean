import OMAReductions.R_mo_309548_c2_R1

-- Credit: @sashaMSU
-- Credit: @para1lel for the reduction and the ray continuity argument.
section
open scoped Manifold ContDiff Topology
open Filter Set Metric

variable {A B P : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [TopologicalSpace B] [T2Space B] [TopologicalSpace P]

-- For small times the given curves agree with a continuous Picard-Lindelöf flow in a chart:
-- while the flow stays in the coordinate patch, local uniqueness propagates the equality.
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
  have hball : closedBall (x p) (r : ℝ) ∈ 𝓝 (x p) := closedBall_mem_nhds _ hr
  have htend : Tendsto α (𝓝 (x p,0)) (𝓝 (α (x p,0))) :=
    hc.continuousAt (prod_mem_nhds hball (Icc_mem_nhds (by linarith) (by linarith)))
  rw [(hα _ (mem_of_mem_nhds hball)).1] at htend
  obtain ⟨U,hU,V,hV,hUV⟩ := mem_nhds_prod_iff.mp (htend
    ((c.open_target.eventually_mem (c.map_source hm)).and (hv.eventually (by simp))))
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp (inter_mem hV
    (Ioo_mem_nhds (by linarith : 0-ε < 0) (by linarith : 0 < 0+ε)))
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have hseg (u) (hu : u ∈ Icc 0 t) : u ∈ V ∧ u ∈ Ioo (0-ε) (0+ε) :=
    hsub (by rw [Real.ball_eq_Ioo]; exact ⟨by linarith [hu.1], by linarith [hu.2, ht.2]⟩)
  have htt : t ∈ Icc 0 t := right_mem_Icc.mpr ht.1.le
  have hgood (q) (hq : x q ∈ U) (u) (hu : u ∈ Icc 0 t) := hUV (mk_mem_prod hq (hseg u hu).1)
  apply ((c.symm.continuousAt (hgood p (mem_of_mem_nhds hU) t htt).1).comp (f := fun q => α (x q,t))
    ((hc.continuousAt (prod_mem_nhds hball (Icc_mem_nhds (hseg t htt).2.1 (hseg t htt).2.2))).comp
      (f := fun q => (x q,t)) (hx.prodMk_nhds continuousAt_const))).congr
  filter_upwards [hx hU, hx hball, h0 (c.open_source.mem_nhds hm)] with q hq hq' hq0
  have hsol (u) (hu : u ∈ Icc 0 t) :
      ∀ᶠ w in 𝓝 u, HasDerivAt (fun s => α (x q,s)) (v (α (x q,w))) w := by
    filter_upwards [Ioo_mem_nhds (hseg u hu).2.1 (hseg u hu).2.2] with w hw
    exact ((hα _ hq').2 w (Ioo_subset_Icc_self hw)).hasDerivAt (Icc_mem_nhds hw.1 hw.2)
  have ha (u) (hu : u ∈ Icc 0 t) := (hsol u hu).self_of_nhds.continuousAt
  symm
  have hclosed : IsClosed ({u | γ q u = c.symm (α (x q,u))} ∩ Icc 0 t) := by
    rw [inter_comm]
    exact isClosed_Icc.isClosed_eq (hγ q).continuousOn fun u hu =>
      ((c.symm.continuousAt (hgood q hq u hu).1).comp (f := fun s => α (x q,s)) (ha u hu)).continuousWithinAt
  refine hclosed.Icc_subset_of_forall_mem_nhdsWithin
    ((c.left_inv hq0).symm.trans (congrArg c.symm (hα _ hq').1.symm))
    (fun u ⟨(he : γ q u = _), hu⟩ => ?_) htt
  have hu' := Ico_subset_Icc_self hu
  obtain ⟨hm, hv⟩ := hgood q hq u hu'
  have hg : γ q u ∈ c.source := he ▸ c.map_target hm
  have heq : (c ∘ γ q) u = α (x q,u) := by simp [he, hm]
  obtain ⟨K,s,hs,hK⟩ := hv.exists_lipschitzOnWith
  have hl : ∀ᶠ w in 𝓝 u, γ q w ∈ c.source := (hγ q).continuousAt (c.open_source.mem_nhds hg)
  have hevent := ODE_solution_unique_of_eventually (v := fun _ => v) (s := fun _ => s)
    (.of_forall fun _ => hK)
    ((hl.mono (hd q)).and (((c.continuousAt hg).comp (hγ q).continuousAt).preimage_mem_nhds (heq ▸ hs)))
    ((hsol u hu').and (ha u hu' hs)) heq
  refine mem_nhdsWithin_of_mem_nhds ?_
  filter_upwards [hevent, hl] with w h1 h2
  exact (c.left_inv h2).symm.trans (congrArg c.symm h1)

theorem OMA.solution : OMA.R_mo_309548_c2_R1.H1 := by
  intro E _ _ _ G _ _ _ _ _ _ _ f hf
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have f0 : f 0 = 1 := by simpa using (hf 0).1 0 0
  have rc (X : E) : Continuous fun t : ℝ => f (t • X) := continuous_of_continuousAt_zero
    (AddMonoidHom.mk' (G := Additive G) (fun t : ℝ => f (t • X)) (hf X).1) (hf X).2.1
  let e := chartAt E (1 : G)
  let m := fun z : E × E => e (e.symm z.1 * e.symm z.2)
  have h1 : (1 : G) ∈ e.source := mem_chart_source E 1
  -- the local product in the chart at the identity is smooth
  have ms (g : G) (hg : g ∈ e.source) : ContDiffAt ℝ 2 m (e g, e 1) :=
    ((contMDiffAt_iff_of_mem_source (I := 𝓘(ℝ, E).prod 𝓘(ℝ, E)) (I' := 𝓘(ℝ, E))
      (x := ((1 : G), (1 : G))) (x' := (g, 1)) (y := (1 : G)) (mk_mem_prod hg h1) (by simpa)).1
      (contMDiff_mul 𝓘(ℝ, E) 2).contMDiffAt).2.contDiffAt (by simp)
  rw [continuous_iff_continuousAt]
  intro X
  -- Keep X as a constant second coordinate of an autonomous ODE with velocity D₂m(z,e) X.
  have ray : ∀ᶠ t in 𝓝[>] (0 : ℝ), ContinuousAt (fun Y => f (t • Y)) X := by
    let c := e.prod (OpenPartialHomeomorph.refl E)
    let v : E × E → E × E := fun z => (fderiv ℝ m (z.1, e 1) (0, z.2), 0)
    let γ : E → ℝ → G × E := fun Y t => (f (t • Y),Y)
    have hc (Y : E) : Continuous (γ Y) := (rc Y).prodMk continuous_const
    have hm : γ X 0 ∈ c.source := by simp [c, γ, f0, h1]
    have h0 : ContinuousAt (fun Y => γ Y 0) X := by
      simp only [γ, zero_smul]
      fun_prop
    have hv : ContDiffAt ℝ 1 v (c (γ X 0)) := by
      have d : ContDiffAt ℝ 1 (fderiv ℝ m) (e 1, e 1) := (ms 1 h1).fderiv_right (by norm_num)
      rw [show c (γ X 0) = (e 1, X) by simp [c, γ, f0]]
      exact ((d.comp (e 1, X) (f := fun z : E × E => (z.1, e 1)) (by fun_prop)).clm_apply
        (by fun_prop)).prodMk contDiffAt_const
    have hd (Y : E) (t : ℝ) (ht : γ Y t ∈ c.source) : HasDerivAt (c ∘ γ Y) (v (c (γ Y t))) t := by
      have hg : f (t • Y) ∈ e.source := ht.1
      have initial : HasDerivAt (fun u : ℝ => e (f (u • Y))) Y (t-t) := by
        have h := (hf Y).2.2
        simp only [writtenInExtChartAt, zero_smul, f0, modelWithCornersSelf_coe, range_id] at h
        rw [sub_self]
        exact hasDerivAt_iff_hasFDerivAt.2 (h.hasFDerivAt univ_mem)
      have dm := ((ms _ hg).differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt_of_eq t
        ((hasDerivAt_const t (e (f (t • Y)))).prodMk (initial.comp_sub_const t t)) (by simp [f0])
      refine (dm.congr_of_eventuallyEq (f₁ := fun u => e (f (u • Y))) ?_).prodMk (hasDerivAt_const t Y)
      have hh : ContinuousAt (fun u : ℝ => f ((u-t) • Y)) t :=
        ((rc Y).comp (continuous_sub_right t)).continuousAt
      filter_upwards [hh.preimage_mem_nhds
        (e.open_source.mem_nhds (show f ((t-t) • Y) ∈ e.source by simpa [f0]))] with u hu
      simp [m, e.left_inv hg, e.left_inv hu, ← (hf Y).1]
    filter_upwards [smallTime c v γ hc hd X h0 hm hv] with t ht
    exact ht.fst
  have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  obtain ⟨n,hn,h⟩ := ((eventually_gt_atTop 0).and (ht.eventually ray)).exists
  have power (Y : E) (k : ℕ) : f (((k : ℝ) * (n : ℝ)⁻¹) • Y) = f ((n : ℝ)⁻¹ • Y) ^ k := by
    induction k <;> simp [add_mul, (hf _).1, pow_succ, *]
  exact (h.pow n).congr <| .of_forall fun Y => by simp [← power, hn.ne']

end
