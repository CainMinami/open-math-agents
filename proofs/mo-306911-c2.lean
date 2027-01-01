import OMAStatements.S_mo_306911_c2

open Set Filter MeasureTheory OMA.S_mo_306911_c2
open scoped Topology
namespace Correction306911
variable {X : Type} [TopologicalSpace X] [T35Space X]
  [MeasurableSpace X] [BorelSpace X]

omit [T35Space X] in
private theorem fromUltra (p : StoneCech X) (u : Ultrafilter X)
    (hu : ∀ U, IsOpen U → p ∈ U → stoneCechUnit ⁻¹' U ∈ u) :
    ∃ m, Represents p m ∧ ∀ s, MeasurableSet s → (m s = 1 ↔ s ∈ u) := by
  classical
  let m : Set X → ℕ := fun s => if MeasurableSet s ∧ s ∈ u then 1 else 0
  refine ⟨m, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro s hs
    simp [m, hs]
  · intro s
    unfold m
    split <;> simp
  · simp [m, show (∅ : Set X) ∉ u from fun h => (nonempty_of_mem (f := (u : Filter X)) h).ne_empty rfl]
  · simp [m, show (univ : Set X) ∈ u from univ_mem]
  · intro s t hs ht hd
    have hn : ¬ (s ∈ u ∧ t ∈ u) := by
      rintro ⟨a,b⟩
      have h : s ∩ t ∈ u := inter_mem a b
      rw [disjoint_iff_inter_eq_empty.mp hd] at h
      simp at h
    by_cases a : s ∈ u
    · have b : t ∉ u := fun b => hn ⟨a,b⟩
      simp [m, hs, ht, hs.union ht, Ultrafilter.union_mem_iff, a, b]
    · simp [m, hs, ht, hs.union ht, Ultrafilter.union_mem_iff, a]
  · intro U hU hp
    simp [m, (hU.preimage continuous_stoneCechUnit).measurableSet, hu U hU hp]
  · intro s hs
    simp [m, hs]

private theorem existsRep (p : StoneCech X) : ∃ m, Represents p m := by
  let f := comap stoneCechUnit (𝓝 p)
  have : f.NeBot := by
    apply comap_neBot_iff.mpr
    intro t ht
    obtain ⟨_, hy, x, rfl⟩ := mem_closure_iff_nhds.mp (denseRange_stoneCechUnit p) t ht
    exact ⟨x, hy⟩
  obtain ⟨m, hm, _⟩ := fromUltra p (Ultrafilter.of f)
    (fun U hU hp => Ultrafilter.of_le f (mem_comap.mpr ⟨U,hU.mem_nhds hp,Subset.rfl⟩))
  exact ⟨m, hm⟩

private theorem necessary (h : ∀ p : StoneCech X, ∃! m, Represents p m) :
    DiscreteTopology X := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  change y = x at hy
  subst y
  by_contra hn
  have : (𝓝[({x} : Set X)ᶜ] x).NeBot := by
    apply mem_closure_iff_nhdsWithin_neBot.mp
    rw [closure_compl]
    exact fun hx => hn (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨m, hm, em⟩ := fromUltra (stoneCechUnit x) (pure x)
    (fun _ _ hp => hp)
  obtain ⟨n, hn', en⟩ := fromUltra (stoneCechUnit x) (Ultrafilter.of (𝓝[({x} : Set X)ᶜ] x))
    (fun U hU hp => Ultrafilter.of_le _ (mem_nhdsWithin_of_mem_nhds
      ((hU.preimage continuous_stoneCechUnit).mem_nhds hp)))
  have he := (em {x} (measurableSet_singleton x)).mpr (by simp)
  rw [(h _).unique hm hn'] at he
  exact Ultrafilter.compl_mem_iff_notMem.mp
    (Ultrafilter.of_le _ self_mem_nhdsWithin) ((en _ (measurableSet_singleton x)).mp he)

private theorem sufficient [DiscreteTopology X] (p : StoneCech X) :
    ∃! m, Represents p m := by
  classical
  obtain ⟨m, hm⟩ := existsRep p
  refine ⟨m, hm, ?_⟩
  intro n hn
  funext s
  have hs := (isOpen_discrete s).measurableSet
  let g : X → Bool := fun x => decide (x ∈ s)
  have cg : Continuous g := continuous_of_discreteTopology
  let G := stoneCechExtend cg
  have hg (x : X) : G (stoneCechUnit x) = g x :=
    congrFun (stoneCechExtend_extends cg) x
  have full (a : Set X → ℕ) (ha : Represents p a) :
      a (stoneCechUnit ⁻¹' (G ⁻¹' {G p})) = 1 :=
    ha.2.2.2.2.2 _ ((isOpen_discrete _).preimage (continuous_stoneCechExtend cg)) rfl
  have a := full n hn
  have b := full m hm
  cases e : G p with
  | false =>
    have he : stoneCechUnit ⁻¹' (G ⁻¹' {G p}) = sᶜ := by
      ext x
      simp [hg, e, g]
    rw [he] at a b
    have c := hn.2.2.2.2.1 s sᶜ hs hs.compl disjoint_compl_right
    have d := hm.2.2.2.2.1 s sᶜ hs hs.compl disjoint_compl_right
    rw [union_compl_self, hn.2.2.2.1, a] at c
    rw [union_compl_self, hm.2.2.2.1, b] at d
    omega
  | true =>
    have he : stoneCechUnit ⁻¹' (G ⁻¹' {G p}) = s := by
      ext x
      simp [hg, e, g]
    rw [he] at a b
    exact a.trans b.symm

private theorem tight (p : StoneCech X) :
    (∃ μ, TightRep p μ) ↔ p ∈ range stoneCechUnit := by
  constructor
  · rintro ⟨μ, hμ, _, ⟨K, hK, hk⟩, h⟩
    have := hμ
    by_contra hp
    have ho := (hK.image continuous_stoneCechUnit).isClosed.isOpen_compl
    have he := h _ ho (fun ⟨x, _, hx⟩ => hp ⟨x,hx⟩)
    have hz : μ Kᶜ = 0 := by
      rw [measure_compl hK.isClosed.measurableSet (measure_ne_top μ K), hk,
        measure_univ, tsub_self]
    have hs : stoneCechUnit ⁻¹' (stoneCechUnit '' K)ᶜ ⊆ Kᶜ :=
      fun x hx hKx => hx ⟨x,hKx,rfl⟩
    exact one_ne_zero (he.symm.trans (measure_mono_null hs hz))
  · rintro ⟨x, rfl⟩
    refine ⟨Measure.dirac x, inferInstance, ?_, ⟨{x}, isCompact_singleton,
      Measure.dirac_apply_of_mem (mem_singleton x)⟩, fun _ _ hp =>
        Measure.dirac_apply_of_mem hp⟩
    intro s _
    by_cases hx : x ∈ s <;> simp [Measure.dirac_apply, hx]

end Correction306911
open Correction306911

theorem OMA.solution : type_of% @OMA.S_mo_306911_c2.main := by
  intro X _ _ _ _
  refine ⟨existsRep, ?_, ⟨necessary, fun h => ?_⟩, tight, ?_⟩
  · intro p q m hp hq
    by_contra hne
    obtain ⟨U,V,hU,hV,hu,hv,hd⟩ := t2_separation hne
    have a := hp.2.2.2.2.2 U hU hu
    have b := hq.2.2.2.2.2 V hV hv
    have c := hp.2.2.2.2.1 _ _ (hU.preimage continuous_stoneCechUnit).measurableSet
      (hV.preimage continuous_stoneCechUnit).measurableSet (hd.preimage stoneCechUnit)
    rw [a,b] at c
    rcases hp.2.1 (stoneCechUnit ⁻¹' U ∪ stoneCechUnit ⁻¹' V) with h | h <;> omega
  · have := h
    exact sufficient
  · simp only [tight]
    rw [← isCompact_univ_iff, isEmbedding_stoneCechUnit.isCompact_iff, image_univ]
    constructor
    · intro h
      rw [show range (stoneCechUnit : X → StoneCech X) = univ from eq_univ_of_forall h]
      exact isCompact_univ
    · intro h p
      exact h.isClosed.closure_subset (denseRange_stoneCechUnit p)
