import OMAStatements.S_mo_255073_c2

namespace OMA.S_mo_255073_c2

variable {G : Type} [Group G] {s : Set G} {x : G} {f : MulAut G}

private lemma mem_stab :
    f ∈ stab s ↔ s ⊆ (fixedSubgroup f : Set G) :=
  mem_fixingSubgroup_iff (MulAut G)

private lemma mem_point :
    f ∈ stab {x} ↔ x ∈ fixedSubgroup f :=
  mem_stab.trans Set.singleton_subset_iff

/-- 由逐点稳定子确定的共同不动点子群。 -/
private def hull (s : Set G) : Subgroup G :=
  ⨅ f : stab s, fixedSubgroup f.val

private lemma mem_hull :
    x ∈ hull s ↔ stab s ≤ stab {x} := by
  unfold hull
  rw [Subgroup.mem_iInf]
  exact ⟨fun h _ hf => mem_point.mpr (h ⟨_, hf⟩),
    fun h f => mem_point.mp (h f.property)⟩

private lemma subset_hull (s : Set G) : s ⊆ (hull s : Set G) := by
  intro x hx
  exact mem_hull.mpr fun _ hf => mem_point.mpr (mem_stab.mp hf hx)

private lemma hull_le_fixed (hf : f ∈ stab s) : hull s ≤ fixedSubgroup f :=
  fun _ hx => mem_point.mp (mem_hull.mp hx hf)

private lemma hull_eq (h : fixedSubgroup f = hull s) :
    f ∈ stab s ∧ ∀ t : Set G, f ∈ stab t → stab s ≤ stab t := by
  constructor
  · apply mem_stab.mpr
    rw [h]
    exact subset_hull s
  · intro t ht g hg
    apply mem_stab.mpr
    have ht' := mem_stab.mp ht
    rw [h] at ht'
    exact fun y hy => hull_le_fixed hg (ht' hy)

/-- 覆盖条件等价于每个共同不动点子群都可以用一个自同构实现。 -/
private lemma noCover_iff :
    noCover G ↔ ∀ s : Set G, hull s ∈ Set.range (fixedSubgroup (G := G)) := by
  classical
  constructor
  · intro h s
    obtain ⟨f, hf, hout⟩ := Set.not_subset.mp (h _ ⟨s, rfl⟩)
    refine ⟨f, le_antisymm ?_ (hull_le_fixed hf)⟩
    intro y hy
    apply mem_hull.mpr
    by_contra hle
    have he : stab (s ∪ {y}) = stab s ⊓ stab {y} :=
      fixingSubgroup_union (MulAut G) G
    have hlt : stab (s ∪ {y}) < stab s := by
      rw [he]
      exact lt_of_le_not_ge inf_le_left fun h' => hle (h'.trans inf_le_right)
    apply hout
    refine Set.mem_iUnion₂.mpr ⟨stab (s ∪ {y}), ⟨⟨_, rfl⟩, hlt⟩, ?_⟩
    change f ∈ stab (s ∪ {y})
    rw [he]
    exact ⟨hf, mem_point.mpr hy⟩
  · rintro h _ ⟨s, rfl⟩ hcover
    obtain ⟨f, hf⟩ := h s
    obtain ⟨hfs, hmin⟩ := hull_eq hf
    obtain ⟨_, ⟨⟨t, rfl⟩, ht⟩, hft⟩ := Set.mem_iUnion₂.mp (hcover hfs)
    exact ht.not_ge (hmin t hft)

variable [Finite G]

private lemma meet_hull (h : InfClosed (Set.range (fixedSubgroup (G := G)))) (s : Set G) :
    hull s ∈ Set.range (fixedSubgroup (G := G)) := by
  have : Finite (MulAut G) := Finite.of_injective (fun f : MulAut G => (f : G → G))
    (fun _ _ he => MulEquiv.ext (congrFun he))
  unfold hull
  exact h.iInf_mem_of_nonempty fun f => ⟨f.val, rfl⟩

private lemma generation_of_lattice
    (h : IsSublattice (Set.range (fixedSubgroup (G := G)))) : unaryGeneration G := by
  intro s y hy
  let J := ⨆ x : ↥(insert (1 : G) s), hull {x.val}
  have : Nonempty ↥(insert (1 : G) s) := ⟨⟨1, Set.mem_insert _ _⟩⟩
  have hJ : J ∈ Set.range (fixedSubgroup (G := G)) :=
    h.1.iSup_mem_of_nonempty fun x => meet_hull h.2 {x.val}
  obtain ⟨f, hf⟩ := hJ
  have hfs : f ∈ stab s := by
    apply mem_stab.mpr
    rw [hf]
    intro x hx
    have hi : hull {x} ≤ J :=
      le_iSup (fun t : ↥(insert (1 : G) s) => hull {t.val}) ⟨x, Set.mem_insert_of_mem _ hx⟩
    exact hi (subset_hull {x} (Set.mem_singleton x))
  have hyJ : y ∈ J := hf ▸ mem_point.mp (hy.1 hfs)
  have hle : J ≤ Subgroup.closure {z : G | ∃ x ∈ insert (1 : G) s, stab {x} ≤ stab {z}} := by
    refine iSup_le fun x z hz => Subgroup.subset_closure ?_
    exact ⟨x.val, x.property, mem_hull.mp hz⟩
  exact hle hyJ

/-- 在有限集内缩小到极小依赖，再用单点关系恢复该依赖。 -/
private lemma generated_hull (h : unaryGeneration G) (s : Set G) (K : Subgroup G)
    (hK : ∀ x ∈ insert (1 : G) s, hull {x} ≤ K) : hull s ≤ K := by
  intro y hy
  obtain ⟨t, hts, ht⟩ := exists_minimal_le_of_wellFoundedLT
    (fun u : Set G => stab u ≤ stab {y}) s (mem_hull.mp hy)
  refine (Subgroup.closure_le K).mpr ?_ (h t y ht)
  rintro z ⟨x, hx, hz⟩
  exact hK x (Set.insert_subset_insert hts hx) (mem_hull.mpr hz)

private lemma lattice_of_conditions (hc : noCover G) (hg : unaryGeneration G) :
    IsSublattice (Set.range (fixedSubgroup (G := G))) := by
  have hr := noCover_iff.mp hc
  constructor
  · rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
    let s := (fixedSubgroup f : Set G) ∪ (fixedSubgroup g : Set G)
    have he : hull s = fixedSubgroup f ⊔ fixedSubgroup g := by
      apply le_antisymm
      · apply generated_hull hg
        intro x hx
        have hx' : x ∈ s := Set.insert_subset
          (show (1 : G) ∈ s from Or.inl (fixedSubgroup f).one_mem) (Set.Subset.refl s) hx
        rcases hx' with hxf | hxg
        · exact (hull_le_fixed (mem_point.mpr hxf)).trans le_sup_left
        · exact (hull_le_fixed (mem_point.mpr hxg)).trans le_sup_right
      · exact sup_le (fun _ hx => subset_hull s (Or.inl hx))
          (fun _ hx => subset_hull s (Or.inr hx))
    rw [← he]
    exact hr s
  · rintro _ ⟨f, rfl⟩ _ ⟨g, rfl⟩
    let H := fixedSubgroup f ⊓ fixedSubgroup g
    have he : hull (H : Set G) = H :=
      le_antisymm (le_inf (hull_le_fixed (mem_stab.mpr inf_le_left))
        (hull_le_fixed (mem_stab.mpr inf_le_right))) (subset_hull _)
    have hm := hr (H : Set G)
    rw [he] at hm
    exact hm

end OMA.S_mo_255073_c2

open OMA.S_mo_255073_c2

theorem OMA.solution : type_of% @OMA.S_mo_255073_c2.main := by
  intro G _ _
  exact ⟨fun h => ⟨noCover_iff.mpr (meet_hull h.2), generation_of_lattice h⟩,
    fun h => lattice_of_conditions h.1 h.2⟩
