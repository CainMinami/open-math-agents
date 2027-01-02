import OMAStatements.S_mo_179576_c2

namespace OMA.P_mo_179576_c2

open OMA.S_mo_179576_c2

theorem main_proof :
    ∀ (G X : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [LocallyCompactSpace G] [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X] (x : X),
      ¬ CompactSpace G → IsPeriodicPoint G x → IsRecurrentPoint G x := by
  intro G X _ _ _ _ _ _ _ x hnc hper U hU K hK
  let H : Subgroup G := MulAction.stabilizer G x
  have : CompactSpace (G ⧸ H) := hper
  by_contra hno
  push Not at hno
  have hHK : (H : Set G) ⊆ K := by
    intro h hh
    by_contra hnotK
    have hmem : h • x ∈ U := by
      have : h • x = x := hh
      rw [this]
      exact mem_of_mem_nhds hU
    exact hno h hnotK hmem
  obtain ⟨V, hVc, hVnhds⟩ := exists_compact_mem_nhds (1 : G)
  let q : G → G ⧸ H := QuotientGroup.mk
  have hq_open : IsOpenMap q := QuotientGroup.isOpenMap_coe
  have hcover : (Set.univ : Set (G ⧸ H)) ⊆ ⋃ g : G, q '' ((g * ·) '' interior V) := by
    intro y _
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective y
    refine Set.mem_iUnion.mpr ⟨g, g, ?_, rfl⟩
    refine ⟨1, mem_interior_iff_mem_nhds.mpr hVnhds, mul_one g⟩
  have hopen : ∀ g : G, IsOpen (q '' ((g * ·) '' interior V)) := fun g =>
    hq_open _ ((Homeomorph.mulLeft g).isOpenMap _ isOpen_interior)
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _ hopen hcover
  let C : Set G := ⋃ g ∈ s, (g * ·) '' V
  have hCc : IsCompact C :=
    s.isCompact_biUnion fun g _ => hVc.image (continuous_const_mul g)
  have hCH : (Set.univ : Set G) ⊆ (fun p : G × G => p.1 * p.2) '' (C ×ˢ K) := by
    intro g _
    have hqg : q g ∈ ⋃ i ∈ s, q '' ((i * ·) '' interior V) := hs (Set.mem_univ (q g))
    simp only [Set.mem_iUnion, Set.mem_image] at hqg
    obtain ⟨i, hi, c, ⟨v, hv, rfl⟩, hqeq⟩ := hqg
    have hmemH : (i * v)⁻¹ * g ∈ H := by
      exact QuotientGroup.eq.mp hqeq
    refine ⟨(i * v, (i * v)⁻¹ * g), ⟨?_, hHK hmemH⟩, mul_inv_cancel_left (i * v) g⟩
    exact Set.mem_biUnion hi ⟨v, interior_subset hv, rfl⟩
  have huniv_eq : (Set.univ : Set G) = (fun p : G × G => p.1 * p.2) '' (C ×ˢ K) :=
    Set.Subset.antisymm hCH (Set.subset_univ _)
  have hGcomp : IsCompact (Set.univ : Set G) := by
    rw [huniv_eq]
    exact (hCc.prod hK).image continuous_mul
  exact hnc ⟨hGcomp⟩

end OMA.P_mo_179576_c2

theorem OMA.solution : type_of% @OMA.S_mo_179576_c2.main :=
  OMA.P_mo_179576_c2.main_proof
