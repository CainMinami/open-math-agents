import OMAStatements.S_mo_172189_c2
open Topology
private theorem finite_form {𝕜 X : Type} [RCLike 𝕜] (L : (X → 𝕜) →ₗ[𝕜] 𝕜)
    (h : Continuous L) :
    ∃ (s : Finset X) (a : X → 𝕜), ∀ f, L f = ∑ i ∈ s, a i * f i := by
  classical
  have hn : L ⁻¹' ({1}ᶜ : Set 𝕜) ∈ 𝓝 0 :=
    h.continuousAt.preimage_mem_nhds (isClosed_singleton.isOpen_compl.mem_nhds (by simp))
  rw [nhds_pi, Filter.mem_pi'] at hn
  obtain ⟨s, t, ht, hs⟩ := hn
  have hz (g : X → 𝕜) (hg : ∀ i ∈ s, g i = 0) : L g = 0 := by
    by_contra ne
    have hm : L ((L g)⁻¹ • g) ≠ 1 := hs (a := (L g)⁻¹ • g) (by
      intro i hi
      simpa [hg i hi] using mem_of_mem_nhds (ht i))
    exact hm (by simp [ne])
  refine ⟨s, fun i => L (Pi.single i 1), fun f => ?_⟩
  have he := hz (f - ∑ i ∈ s, f i • Pi.single i (1 : 𝕜)) (by
    intro i hi
    simp [Finset.sum_apply, Pi.single_apply, hi])
  rw [map_sub, sub_eq_zero, map_sum] at he
  simpa [mul_comm] using he

theorem OMA.solution : type_of% @OMA.S_mo_172189_c2.main := by
  intro 𝕜 _ X _ _ Y _ _ _ _ _ _ _ _ _ T hT
  let e : C(X, 𝕜) ≃ₜ (X → 𝕜) := ContinuousMap.homeoFnOfDiscrete
  let S : Y →ₗ[𝕜] (X → 𝕜) :=
    { toFun := fun y => e (T y)
      map_add' := fun y w => by rw [map_add]; rfl
      map_smul' := fun c y => by rw [map_smul]; rfl }
  have hc : IsClosed (S.graph : Set (Y × (X → 𝕜))) := by
    have he : (S.graph : Set (Y × (X → 𝕜))) =
        (fun p : Y × (X → 𝕜) => (p.1, e.symm p.2)) ⁻¹' (T.graph : Set _) := by
      ext p
      change p.2 = e (T p.1) ↔ e.symm p.2 = T p.1
      exact e.symm_apply_eq.symm
    rw [he]
    exact hT.preimage (continuous_fst.prodMk (e.symm.continuous.comp continuous_snd))
  suffices Continuous S by
    simpa [Function.comp_def, S] using e.symm.continuous.comp this
  let D : Submodule 𝕜 (Y →ₗ[𝕜] 𝕜) :=
    { carrier := {f | Continuous f}
      zero_mem' := continuous_const
      add_mem' := fun {_ _} hf hg => Continuous.add hf hg
      smul_mem' := fun c _ hf => continuous_const.smul hf }
  let b (i : X) : Y →ₗ[𝕜] 𝕜 := (LinearMap.proj i).comp S
  apply continuous_pi
  intro j
  change b j ∈ D
  by_contra bad
  obtain ⟨Φ, hΦ, hd⟩ := Submodule.exists_dual_map_eq_bot_of_notMem bad inferInstance
  let z : X → 𝕜 := fun i => Φ (b i)
  have outside : ((0 : Y), z) ∉ S.graph := by
    intro he
    change z = S 0 at he
    exact hΦ (by change z j = 0; rw [he, map_zero]; rfl)
  obtain ⟨l, u, hl, hu⟩ := RCLike.geometric_hahn_banach_closed_point (𝕜 := 𝕜)
    (S.graph.restrictScalars ℝ).convex hc outside
  have hz (y : Y) : l (y, S y) = 0 := by
    by_contra hn
    let c : 𝕜 := (u : 𝕜) / l (y, S y)
    have ht := hl (c • (y, S y)) (S.graph.smul_mem c (show (y, S y) ∈ S.graph from rfl))
    rw [map_smul, smul_eq_mul, show c * l (y, S y) = (u : 𝕜) from div_mul_cancel₀ _ hn,
      RCLike.ofReal_re] at ht
    exact lt_irrefl _ ht
  let L := l.toLinearMap.comp (LinearMap.inr 𝕜 Y (X → 𝕜))
  obtain ⟨s, a, ha⟩ := finite_form L (l.continuous.comp (continuous_const.prodMk continuous_id))
  have hm : (∑ i ∈ s, a i • b i) ∈ D := by
    change Continuous ⇑(∑ i ∈ s, a i • b i)
    have he : ⇑(∑ i ∈ s, a i • b i) = fun y => -l (y, 0) := by
      funext y
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      change ∑ i ∈ s, a i * S y i = _
      rw [← ha]
      change l (0, S y) = _
      apply eq_neg_of_add_eq_zero_left
      rw [← map_add]
      simpa using hz y
    rw [he]
    exact (l.continuous.comp (continuous_id.prodMk continuous_const)).neg
  have hv : Φ (∑ i ∈ s, a i • b i) ∈ D.map Φ := ⟨_, hm, rfl⟩
  rw [hd, Submodule.mem_bot, map_sum] at hv
  have hlz : l (0, z) = 0 := by
    change L z = 0
    rw [ha]
    simpa only [map_smul, smul_eq_mul, z] using hv
  have h0 := hl 0 S.graph.zero_mem
  rw [map_zero] at h0
  rw [hlz] at hu
  exact (lt_asymm h0 hu)
