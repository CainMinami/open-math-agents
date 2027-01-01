import OMAStatements.S_mo_431806_c2

open Set OMA.S_mo_431806_c2
open scoped Manifold

variable {S : Type} [TopologicalSpace S]

private theorem moves (h : S ≃ₜ S)
    (hd : ∃ x, DenseRange fun k : ℤ => (h ^ k) x)
    (U : Set S) (hr : interior (closure U) = U) (hb : (frontier U).Nonempty)
    [ConnectedSpace S] : ¬ ∀ x, h x ∈ U ↔ x ∈ U := by
  rintro hi
  obtain ⟨x, hx⟩ := hd
  obtain ⟨hu, hn⟩ := nonempty_frontier_iff.mp hb
  have ho : IsOpen U := hr ▸ (isOpen_interior : IsOpen (interior (closure U)))
  have step (k : ℤ) : (h ^ (k + 1)) x ∈ U ↔ (h ^ k) x ∈ U := by
    rw [add_comm, zpow_add, zpow_one, Homeomorph.mul_apply, hi]
  have allk (k : ℤ) : (h ^ k) x ∈ U ↔ x ∈ U := by
    induction k using Int.induction_on with
    | zero => simp
    | succ i ih => exact (step _).trans ih
    | pred i ih =>
      have e := step (-(i : ℤ) - 1)
      rw [sub_add_cancel] at e
      exact e.symm.trans ih
  obtain ⟨k, hk⟩ := hx.exists_mem_open ho hu
  have hxu := (allk k).mp hk
  have hc : closure U = univ := by
    apply eq_univ_of_forall
    intro y
    apply closure_mono _ (hx y)
    rintro _ ⟨j, rfl⟩
    exact (allk j).mpr hxu
  rw [hc, interior_univ] at hr
  exact hn hr.symm

private theorem orbitExists [ConnectedSpace S] [SecondCountableTopology S] [BaireSpace S]
    (h : S ≃ₜ S)
    (hm : ∀ U : Set S, interior (closure U) = U → (frontier U).Nonempty →
      ¬ ∀ x, h x ∈ U ↔ x ∈ U) :
    ∃ x, DenseRange fun k : ℤ => (h ^ k) x := by
  obtain ⟨b, hc, he, hb⟩ := TopologicalSpace.exists_countable_basis S
  let : Countable b := hc.to_subtype
  let A (i : b) := ⋃ k : ℤ, (h ^ k) ⁻¹' i.val
  have ho (i : b) : IsOpen (A i) :=
    isOpen_iUnion fun k => (hb.isOpen i.property).preimage (h ^ k).continuous
  have hd (i : b) : Dense (A i) := by
    have hi : h ⁻¹' A i = A i := by
      ext x
      change h x ∈ A i ↔ x ∈ A i
      simp only [A, mem_iUnion, mem_preimage]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k + 1, by rw [zpow_add, zpow_one, Homeomorph.mul_apply]; exact hk⟩
      · rintro ⟨k, hk⟩
        refine ⟨k - 1, ?_⟩
        have e := zpow_add h (k - 1) 1
        rw [sub_add_cancel, zpow_one] at e
        rw [← Homeomorph.mul_apply, ← e]
        exact hk
    have hs : A i ⊆ interior (closure (A i)) := interior_maximal subset_closure (ho i)
    have hr : interior (closure (interior (closure (A i)))) = interior (closure (A i)) := by
      exact congrArg interior (subset_antisymm
        (closure_minimal interior_subset isClosed_closure) (closure_mono hs))
    have hn : i.val.Nonempty := nonempty_iff_ne_empty.mpr fun e => he (e ▸ i.property)
    obtain ⟨x, hx⟩ := hn
    have hxA : x ∈ A i := mem_iUnion.mpr ⟨0, by simpa using hx⟩
    have hu : interior (closure (A i)) = univ := by
      by_contra hne
      apply hm _ hr (nonempty_frontier_iff.mpr ⟨⟨x, hs hxA⟩, hne⟩)
      intro y
      change y ∈ h ⁻¹' interior (closure (A i)) ↔ _
      rw [h.preimage_interior, h.preimage_closure, hi]
    intro y
    exact interior_subset (hu.symm ▸ mem_univ y : y ∈ interior (closure (A i)))
  obtain ⟨x, hx⟩ := (dense_iInter_of_isOpen ho hd).nonempty
  refine ⟨x, dense_iff_inter_open.mpr ?_⟩
  rintro V hv ⟨y, hy⟩
  obtain ⟨W, hw, _, hs⟩ := hb.exists_subset_of_mem_open hy hv
  obtain ⟨k, hk⟩ := mem_iUnion.mp (mem_iInter.mp hx (⟨W, hw⟩ : b))
  exact ⟨_, hs hk, k, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_431806_c2.main := by
  classical
  intro S _ _ _ _ _ f g hf hg hd
  have closedHalf : IsClosed {x : EuclideanSpace ℝ (Fin 2) | 0 ≤ x 0} :=
    isClosed_le continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
  let : LocallyCompactSpace (EuclideanHalfSpace 2) := closedHalf.locallyCompactSpace
  let : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace (EuclideanHalfSpace 2) S
  have cancel (U : Set S) : crossings g U = crossings f.symm U ↔
      ∀ x, (g * f) x ∈ U ↔ x ∈ U := by
    have eq : crossings g U = crossings f.symm U ↔ ∀ y, f.symm y ∈ U ↔ g y ∈ U := by
      constructor
      · intro e y
        by_cases hy : y ∈ (𝓡∂ 2).boundary S
        · rw [hg y hy, show f.symm y = y from f.symm_apply_eq.mpr (hf y hy).symm]
        have t := Set.ext_iff.mp e y
        simp only [crossings, mem_ofPred_eq, hy, not_false_eq_true, true_and] at t
        tauto
      · intro e
        ext y
        simp only [crossings, mem_ofPred_eq, e y]
    rw [eq]
    constructor
    · intro e x
      have t := e (f x)
      rw [f.symm_apply_apply] at t
      exact t.symm
    · intro e y
      have t := e (f.symm y)
      rw [Homeomorph.mul_apply, f.apply_symm_apply] at t
      exact t.symm
  constructor
  · intro ht U hr hb _ e
    exact moves _ ht U hr hb ((cancel U).mp e)
  · intro test
    apply orbitExists
    intro U hr hb inv
    apply test U hr hb _ ((cancel U).mpr inv)
    by_contra hn
    apply moves f hd U hr hb
    intro x
    have aux (y : S) : f.symm y ∈ U ↔ y ∈ U := by
      by_cases hx : y ∈ (𝓡∂ 2).boundary S
      · rw [show f.symm y = y from f.symm_apply_eq.mpr (hf y hx).symm]
      exact by_contradiction fun h => hn ⟨y, hx, h⟩
    have t := aux (f x)
    rw [f.symm_apply_apply] at t
    exact t.symm
