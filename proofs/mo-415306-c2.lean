import OMAStatements.S_mo_415306_c2

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_415306_c2.main := by
  intro 𝕜 _ A E _ _ _ _ _ _ _ _ _ e w hmul
  constructor
  · intro h I hI
    obtain ⟨p, hp, hs, hgen⟩ := h I hI
    have hunit : ∀ x ∈ I, x * p = x := by
      intro x hx
      rw [hgen, Ideal.mem_span_singleton] at hx
      obtain ⟨a, rfl⟩ := hx
      rw [mul_right_comm, hp]
    have hpI : p ∈ I := hgen.symm ▸ Ideal.subset_span (Set.mem_singleton p)
    refine ⟨?_, pure p, ‖p‖, inferInstance, ?_, ?_⟩
    · intro x hx
      have hx' := congrArg star (hunit x hx)
      rw [star_mul, hs] at hx'
      exact hx' ▸ I.mul_mem_right (star x) hpI
    · exact show p ∈ I ∧ ‖p‖ ≤ ‖p‖ from ⟨hpI, le_rfl⟩
    · intro x hx
      simpa only [hunit x hx] using tendsto_pure_nhds (fun u => x * u) p
  · intro h I hI
    obtain ⟨hs, F, C, hF, hb, ha⟩ := h I hI
    have hw : Continuous w := by
      apply WeakDual.continuous_of_continuous_eval
      intro y
      change Continuous (fun a => (e a) y)
      exact e.continuous.clm_apply continuous_const
    -- Intersect the Alaoglu ball with the weak-star closed ideal.
    have hc := (WeakDual.isCompact_closedBall (0 : StrongDual 𝕜 E) C).inter_right hI
    obtain ⟨q, ⟨_, ⟨p, hpI, rfl⟩⟩, hcl⟩ := hc (f := F.map w) (by
      apply le_principal_iff.mpr
      change ∀ᶠ u in F, w u ∈ _
      filter_upwards [hb] with u hu
      refine ⟨?_, u, hu.1, rfl⟩
      change e u ∈ Metric.closedBall (0 : StrongDual 𝕜 E) C
      simpa only [Metric.mem_closedBall, dist_zero_right, e.norm_map] using hu.2)
    -- Each orbit has a prescribed norm limit, hence a unique weak-star cluster value.
    have hunit : ∀ x ∈ I, x * p = x := by
      intro x hx
      have ht : Tendsto (fun f : WeakDual 𝕜 E => w (x * e.symm f))
          (F.map w) (𝓝 (w x)) := by
        rw [tendsto_map'_iff]
        apply ((hw.tendsto x).comp (ha x hx)).congr'
        filter_upwards with u
        change w (x * u) = w (x * e.symm (e u))
        rw [e.symm_apply_apply]
      have he := eq_of_nhds_neBot (hcl.map (hmul x).continuousAt ht)
      apply e.injective
      change w (x * e.symm (e p)) = w x at he
      rw [e.symm_apply_apply] at he
      exact congrArg WeakDual.toStrongDual he
    refine ⟨p, hunit p hpI, ?_, ?_⟩
    · have hsp := hunit (star p) (hs p hpI)
      have h' := congrArg star hsp
      rw [star_mul, star_star] at h'
      exact hsp.symm.trans h'
    · apply le_antisymm
      · intro x hx
        exact Ideal.mem_span_singleton.mpr ⟨x, (hunit x hx).symm.trans (mul_comm x p)⟩
      · exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hpI)
