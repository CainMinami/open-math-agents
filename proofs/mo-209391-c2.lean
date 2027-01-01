import OMAStatements.S_mo_209391_c2
open Topology Set Filter OMA.S_mo_209391_c2

private theorem towerOfCopy {X : Type} [TopologicalSpace X] {f : X → X}
    (h : Copy f) : Tower f := by
  obtain ⟨he, hd, hn⟩ := h
  unfold Function.Surjective at hn
  obtain ⟨a, ha⟩ := not_forall.mp hn
  intro n
  have hi : IsEmbedding (f^[n]) ∧ DenseRange (f^[n]) := by
    induction n with
    | zero => exact ⟨IsEmbedding.id, denseRange_id⟩
    | succ n ih =>
      rw [Function.iterate_succ]
      exact ⟨ih.1.comp he, ih.2.comp hd ih.1.continuous⟩
  refine ⟨hi.1, hi.2, ?_, ?_⟩
  · rintro _ ⟨b, rfl⟩
    exact ⟨f b, rfl⟩
  · intro hsub
    obtain ⟨b, hb⟩ := hsub (mem_range_self a)
    exact ha ⟨b, hi.1.injective hb⟩

private theorem contactOfCompact {X : Type} [TopologicalSpace X] [CompactSpace X]
    {f : X → X} (h : Tower f) : Contact f Set.Nonempty := by
  intro n x _
  let s := range (f^[n])
  have : NeBot (𝓝[s] x) := mem_closure_iff_nhdsWithin_neBot.mp ((h n).2.1 x)
  obtain ⟨y, hy, hc⟩ := (isCompact_range (h n).1.continuous).exists_clusterPt
    (f := 𝓝[s] x) inf_le_right
  refine ⟨y, hy, ?_⟩
  intro U hU V hV
  have : NeBot (𝓝 y ⊓ 𝓝[s] x) := hc
  exact Filter.nonempty_of_mem (f := 𝓝 y ⊓ 𝓝[s] x)
    (inter_mem (inter_mem (mem_inf_of_right (mem_nhdsWithin_of_mem_nhds hU))
      (mem_inf_of_left hV)) (mem_inf_of_right self_mem_nhdsWithin))

private theorem infiniteTrace {X : Type} [TopologicalSpace X] [T1Space X]
    {s : Set X} {x : X} (hx : x ∉ s) (h : ∀ U ∈ 𝓝 x, (U ∩ s).Nonempty) :
    ∀ U ∈ 𝓝 x, (U ∩ s).Infinite := by
  intro U hU hfin
  have hm := hfin.isClosed.isOpen_compl.mem_nhds (show x ∈ (U ∩ s)ᶜ from fun p => hx p.2)
  obtain ⟨z, ⟨hz, hz'⟩, hzs⟩ := h _ (inter_mem hU hm)
  exact hz' ⟨hz, hzs⟩

private theorem rationalCopy : ∃ f : ℚ → ℚ, Copy f ∧ range f = {0}ᶜ := by
  let s : Set ℚ := {0}ᶜ
  have hd : Dense s := dense_compl_singleton 0
  let : Nonempty s := ⟨⟨1, one_ne_zero⟩⟩
  let : NoMinOrder s := ⟨fun a => by
    obtain ⟨b, hb, hba⟩ := hd.exists_lt a.val
    exact ⟨⟨b, hb⟩, hba⟩⟩
  let : NoMaxOrder s := ⟨fun a => by
    obtain ⟨b, hb, hab⟩ := hd.exists_gt a.val
    exact ⟨⟨b, hb⟩, hab⟩⟩
  let : DenselyOrdered s := ⟨fun a b hab => by
    obtain ⟨c, hc, hcb⟩ := hd.exists_between (show a.val < b.val from hab)
    exact ⟨⟨c, hc⟩, hcb.1, hcb.2⟩⟩
  let : OrderTopology s := induced_orderTopology (Subtype.val : s → ℚ) Iff.rfl (by
    intro x y hxy
    obtain ⟨z, hz, h⟩ := hd.exists_between hxy
    exact ⟨⟨z, hz⟩, h⟩)
  obtain ⟨e⟩ := Order.iso_of_countable_dense ℚ s
  let f : ℚ → ℚ := Subtype.val ∘ e
  have hr : range f = s := by
    rw [show f = Subtype.val ∘ e from rfl, e.surjective.range_comp]
    exact Subtype.range_coe
  refine ⟨f, ⟨IsEmbedding.subtypeVal.comp e.toHomeomorph.isEmbedding, ?_, ?_⟩, hr⟩
  · exact show Dense (range f) from hr.symm ▸ hd
  · intro hf
    have hz : (0 : ℚ) ∈ range f := hf 0
    rw [hr] at hz
    exact hz rfl

theorem OMA.solution : type_of% @OMA.S_mo_209391_c2.main := by
  refine ⟨?_, ?_, ⟨inferInstance, ?_, rationalCopy⟩, ?_, ?_⟩
  · intro X t c t1 f h
    have ht := towerOfCopy h
    refine ⟨ht, ?_⟩
    intro n x hx
    obtain ⟨y, hy, hxy⟩ := contactOfCompact ht n x hx
    refine ⟨y, hy, ?_⟩
    intro U hu V hv
    rw [inter_assoc]
    apply infiniteTrace (fun p => hx p.2) _ U hu
    intro W hw
    rw [← inter_assoc]
    exact hxy W hw V hv
  · intro X t t1 f h
    have ht := towerOfCopy h
    refine ⟨ht, ?_⟩
    intro n x hx
    apply infiniteTrace hx
    intro U hu
    have := mem_closure_iff_nhdsWithin_neBot.mp ((ht n).2.1 x)
    exact Filter.nonempty_of_mem (f := 𝓝[range (f^[n])] x)
      (inter_mem (mem_nhdsWithin_of_mem_nhds hu) self_mem_nhdsWithin)
  · intro h
    exact not_bddAbove_univ (isCompact_univ (X := ℚ)).bddAbove
  · intro X t c f h
    exact ⟨towerOfCopy h, contactOfCompact (towerOfCopy h)⟩
  · let : TopologicalSpace ℕ := ⊤
    refine ⟨⟨?_⟩, ?_, ⟨⟨⟨induced_top.symm⟩, Nat.succ_injective⟩,
      dense_indiscrete ⟨1, 0, rfl⟩, fun h => ?_⟩⟩
    · intro l hl _
      refine ⟨0, mem_univ _, ?_⟩
      apply ClusterPt.of_le_nhds
      intro U hu
      obtain ⟨V, hV, ho, hz⟩ := mem_nhds_iff.mp hu
      rcases (IndiscreteTopology.isOpen_iff V).mp ho with h | h
      · exact False.elim (by simp [h] at hz)
      · exact mem_of_superset univ_mem (h ▸ hV)
    · intro ht
      rcases (IndiscreteTopology.isClosed_iff ({0} : Set ℕ)).mp isClosed_singleton with h | h
      · exact Set.singleton_nonempty 0 |>.ne_empty h
      · have : 1 ∈ ({0} : Set ℕ) := h.symm ▸ mem_univ 1
        exact one_ne_zero this
    · obtain ⟨n, hn⟩ := h 0
      exact Nat.succ_ne_zero n hn
