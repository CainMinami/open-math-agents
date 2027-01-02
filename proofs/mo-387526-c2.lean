import OMAStatements.S_mo_387526_c2

open Set OMA.S_mo_387526_c2

private theorem cut_min {X : Type} [TopologicalSpace X] {x : X}
    {F : Set (Set X)} (h : CutFamily x F) :
    ∃ s ∈ F, s ⊆ connectedComponent x := by
  obtain ⟨s, hs, hmin⟩ := zorn_superset F h.2.1
  have hx := (h.1 s hs).2
  refine ⟨s, hs, IsPreconnected.subset_connectedComponent ?_ hx⟩
  apply isPreconnected_closed_iff.mpr
  intro a b ha hb hab hsa hsb
  by_contra he
  have hd := Set.not_nonempty_iff_eq_empty.mp he
  rcases hab hx with hxa | hxb
  · have sub := hmin (h.2.2 s hs a b ha hb hab hd hxa) inter_subset_left
    obtain ⟨z, hz, hzb⟩ := hsb
    exact he ⟨z, hz, (sub hz).2, hzb⟩
  · have sub := hmin (h.2.2 s hs b a hb ha (by rwa [union_comm])
      (by rwa [inter_comm b a]) hxb) inter_subset_left
    obtain ⟨z, hz, hza⟩ := hsa
    exact he ⟨z, hz, hza, (sub hz).2⟩

private theorem regions {X : Type} [TopologicalSpace X] (x : X) :
    CutFamily x {s : Set X | IsClosed s ∧ connectedComponent x ⊆ s} := by
  refine ⟨fun s hs => ⟨hs.1, hs.2 mem_connectedComponent⟩, ?_, ?_⟩
  · intro c hc _
    exact ⟨connectedComponent x, ⟨isClosed_connectedComponent, Subset.rfl⟩,
      fun s hs => (hc hs).2⟩
  · intro s hs a b ha hb hab hd hx
    refine ⟨hs.1.inter ha, fun y hy => ⟨hs.2 hy, ?_⟩⟩
    by_contra hya
    obtain ⟨z, hz, hza, hzb⟩ := isPreconnected_closed_iff.mp
      isPreconnected_connectedComponent a b ha hb (hs.2.trans hab)
      ⟨x, mem_connectedComponent, hx⟩ ⟨y, hy, (hab (hs.2 hy)).resolve_left hya⟩
    exact Set.not_nonempty_iff_eq_empty.mpr hd ⟨z, hs.2 hz, hza, hzb⟩

theorem OMA.solution : type_of% @OMA.S_mo_387526_c2.main := by
  intro X _ _ _
  constructor
  · intro h x F hF ι U ho hc
    obtain ⟨s, hs, sub⟩ := cut_min hF
    refine ⟨s, hs, (hF.1 s hs).1.isCompact.elim_finite_subcover U ho ?_⟩
    intro y hy
    obtain ⟨p⟩ := ((h x).joinedIn x mem_connectedComponent y (sub hy)).joined
    exact hc y p ⟨1, p.target⟩
  · intro h x
    suffices connectedComponent x = pathComponent x by
      rw [this]
      exact isPathConnected_pathComponent
    refine Subset.antisymm ?_ (pathComponent_subset_component x)
    intro y hy
    by_contra hn
    let U : Unit → Set X := fun _ => (closure ({y} : Set X))ᶜ
    have cover : ∀ (z : X) (p : Path x z), range p ⊆ ⋃ i, U i := by
      intro z p w hw
      refine mem_iUnion.mpr ⟨(), ?_⟩
      intro hwcl
      have sy : y ⤳ w := specializes_iff_mem_closure.mpr hwcl
      obtain ⟨t, rfl⟩ := hw
      have j : Joined x (p t) := by
        have jt := (PathConnectedSpace.joined (0 : ℝ) (t : ℝ)).map p.continuous_extend
        rw [p.extend_zero, p.extend_apply t.property] at jt
        exact jt
      exact hn (j.trans (sy.joinedIn (mem_univ _) (mem_univ _)).joined.symm)
    obtain ⟨s, hs, t, ht⟩ := h x _ (regions x) Unit U
      (fun _ => isClosed_closure.isOpen_compl) cover
    obtain ⟨i, hi⟩ := mem_iUnion.mp (ht (hs.2 hy))
    obtain ⟨_, hi⟩ := mem_iUnion.mp hi
    exact hi (subset_closure (mem_singleton y))
