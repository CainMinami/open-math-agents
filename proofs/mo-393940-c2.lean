import OMAStatements.S_mo_393940_c2

open OMA.S_mo_393940_c2 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_393940_c2.main := by
  intro E _ _ _
  let C : Submodule ℂ (TemperedDistribution E ℂ) :=
    { carrier := {u | CompactlySupported u}
      zero_mem' := ⟨∅, isCompact_empty, fun _ _ _ => rfl⟩
      add_mem' := by
        rintro u v ⟨K, hK, hu⟩ ⟨L, hL, hv⟩
        refine ⟨K ∪ L, hK.union hL, fun φ hφ hd => ?_⟩
        change u φ + v φ = 0
        rw [hu φ hφ (hd.mono_left Set.subset_union_left),
          hv φ hφ (hd.mono_left Set.subset_union_right), add_zero]
      smul_mem' := by
        rintro a u ⟨K, hK, hu⟩
        refine ⟨K, hK, fun φ hφ hd => ?_⟩
        change a • u φ = 0
        rw [hu φ hφ hd, smul_zero] }
  have delta_mem (x : E) : TemperedDistribution.delta x ∈ C := by
    refine ⟨{x}, isCompact_singleton, fun φ _ hd => ?_⟩
    rw [TemperedDistribution.delta_apply]
    exact by_contra fun h => Set.disjoint_left.mp hd (Set.mem_singleton x)
      (subset_tsupport φ h)
  -- On a finite-dimensional test space, point evaluations separate vectors,
  -- so restrictions of compactly supported distributions exhaust its dual.
  have interpolate (u : TemperedDistribution E ℂ) (s : Finset (SchwartzMap E ℂ)) :
      ∃ v ∈ C, ∀ φ ∈ s, v φ = u φ := by
    let V := Submodule.span ℂ (↑s : Set (SchwartzMap E ℂ))
    have : FiniteDimensional ℂ V := FiniteDimensional.span_of_finite ℂ s.finite_toSet
    let R : TemperedDistribution E ℂ →ₗ[ℂ] Module.Dual ℂ V :=
      { toFun := fun v => v.toLinearMap.comp V.subtype
        map_add' := by intros; rfl
        map_smul' := by intros; rfl }
    have h : (C.map R).dualCoannihilator = ⊥ := by
      apply eq_bot_iff.mpr
      intro φ hφ
      rw [Submodule.mem_bot]
      apply Subtype.ext
      apply SchwartzMap.ext
      intro x
      exact (Submodule.mem_dualCoannihilator φ).mp hφ _
        (Submodule.mem_map.mpr ⟨_, delta_mem x, rfl⟩)
    have hall : C.map R = ⊤ := by
      rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := C.map R), h,
        Submodule.dualAnnihilator_bot]
    obtain ⟨v, hv, he⟩ := Submodule.mem_map.mp (show R u ∈ C.map R by rw [hall]; trivial)
    exact ⟨v, hv, fun φ hφ => DFunLike.congr_fun he
      ⟨φ, Submodule.subset_span (show φ ∈ (↑s : Set _) from hφ)⟩⟩
  have dense : Dense (C : Set (TemperedDistribution E ℂ)) := by
    intro u
    choose v hv he using interpolate u
    have ht : Tendsto v atTop (𝓝 u) := by
      apply PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr
      intro φ
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ({φ} : Finset (SchwartzMap E ℂ))] with s hs
      exact (he s φ (hs (Finset.mem_singleton_self φ))).symm
    exact mem_closure_of_tendsto ht (Eventually.of_forall hv)
  refine ⟨dense, fun P hP h u => ?_⟩
  exact closure_minimal (show (C : Set _) ⊆ {v | P v} from fun v hv => h v hv) hP (dense u)
