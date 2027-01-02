import OMAStatements.S_mo_284104_c2

theorem OMA.solution : type_of% @OMA.S_mo_284104_c2.main := by
  intro A _ _ _ _ _ _ _ B C _ _ s t hs ht
  let D := (Algebra.adjoin ℂ (s ∩ t)).toSubmodule
  have db : D ≤ B.toSubmodule := by
    rw [← hs]
    exact fun _ hx => Algebra.adjoin_mono Set.inter_subset_left hx
  have dc : D ≤ C.toSubmodule := by
    rw [← ht]
    exact fun _ hx => Algebra.adjoin_mono Set.inter_subset_right hx
  rw [← Algebra.adjoin_eq_span]
  constructor
  · intro h
    obtain ⟨U, hu, he⟩ := IsModularLattice.exists_disjoint_and_sup_eq dc
    have uc : U ≤ C.toSubmodule := he ▸ le_sup_right
    have ub : Disjoint U B.toSubmodule := by
      refine Submodule.disjoint_def.mpr fun x xu xb => ?_
      apply Submodule.disjoint_def.mp hu _ _ xu
      change x ∈ Algebra.adjoin ℂ (s ∩ t)
      rw [← h]
      exact ⟨xb, uc xu⟩
    obtain ⟨V, uv, hv⟩ := ub.exists_isCompl
    let P := B.toSubmodule.projection V hv.symm
    have fixB : ∀ x ∈ B, P x = x := fun x hx =>
      Submodule.projection_apply_left hv.symm ⟨x, hx⟩
    refine ⟨P, fun x => Submodule.projection_apply_mem hv.symm x, ?_, ?_⟩
    · intro x hx
      apply fixB
      rw [← hs]
      exact (Algebra.adjoin_toSubmodule_le ℂ).mp le_rfl hx
    · intro y hy
      have yc : y ∈ C.toSubmodule := by
        rw [← ht]
        exact (Algebra.adjoin_toSubmodule_le ℂ).mp le_rfl hy
      rw [← he] at yc
      obtain ⟨d, hd, u, uin, rfl⟩ := Submodule.mem_sup.mp yc
      have zu : P u = 0 := (Submodule.projection_apply_eq_zero_iff hv.symm).mpr (uv uin)
      rw [map_add, fixB d (db hd), zu, add_zero]
      exact hd
  · rintro ⟨P, _, ps, pt⟩
    have bf : B.toSubmodule ≤ LinearMap.ker (P - LinearMap.id) := by
      rw [← hs, Algebra.adjoin_toSubmodule_le]
      intro x hx
      exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (ps x hx))
    have ct : C.toSubmodule ≤ D.comap P := by
      rw [← ht, Algebra.adjoin_toSubmodule_le]
      exact fun x hx => pt x hx
    refine le_antisymm ?_ (le_inf (fun _ hx => db hx) (fun _ hx => dc hx))
    intro x hx
    have eq : P x = x := sub_eq_zero.mp (LinearMap.mem_ker.mp (bf hx.1))
    have px : P x ∈ D := ct hx.2
    rwa [eq] at px
