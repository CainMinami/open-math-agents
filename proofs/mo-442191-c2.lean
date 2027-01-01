import OMAStatements.S_mo_442191_c2
open Set OMA.S_mo_442191_c2
section
local instance : TopologicalSpace Prop := ⊥
local instance : DiscreteTopology Prop := ⟨rfl⟩
variable (X : Type)
private theorem productOps : Operations X (inferInstanceAs (TopologicalSpace (X → Prop))) := by
  let : TopologicalSpace (Set X) := inferInstanceAs (TopologicalSpace (X → Prop))
  refine ⟨?_, ?_, ?_⟩
  all_goals
    apply continuous_pi
    intro x
    have h : Continuous (fun ab : Set X × Set X => (ab.1 x, ab.2 x)) :=
      ((continuous_apply x).comp continuous_fst).prodMk ((continuous_apply x).comp continuous_snd)
  · exact (continuous_of_discreteTopology (f := fun z : Prop × Prop => z.1 ∨ z.2)).comp h
  · exact (continuous_of_discreteTopology (f := fun z : Prop × Prop => z.1 ∧ z.2)).comp h
  · exact (continuous_of_discreteTopology (f := fun z : Prop × Prop => z.1 ∧ ¬z.2)).comp h

private theorem productExists :
    ∃ t : TopologicalSpace (Set X), Operations X t ∧
      @CompactSpace (Set X) t ∧ @T2Space (Set X) t :=
  ⟨_, productOps X, inferInstanceAs (CompactSpace (X → Prop)),
    inferInstanceAs (T2Space (X → Prop))⟩
end

private theorem forcesDiscrete {X : Type} [TopologicalSpace X]
    (t : TopologicalSpace (Set X)) (ops : Operations X t)
    (hs : Singletons X t) (hv : Visible X t) : DiscreteTopology X := by
  let _ : TopologicalSpace (Set X) := t
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro x
  have h : Continuous (fun y : X => ({y} : Set X)) := hs
  have hi : Continuous (fun y : X => ({x} : Set X) ∩ {y}) :=
    ops.2.1.comp (continuous_const.prodMk h)
  have hd : Continuous (fun y : X => ({x} : Set X) \ {y}) :=
    ops.2.2.comp (continuous_const.prodMk h)
  by_contra hn
  apply hv x
  apply inseparable_iff_forall_isOpen.mpr
  intro U hU
  constructor
  · intro hx
    by_contra he
    apply hn
    convert hU.preimage hi using 1
    ext y
    by_cases hy : y = x
    · subst y
      simp [hx]
    · have e : ({x} : Set X) ∩ {y} = ∅ := by
        ext z
        simp
        grind
      simp [e, he, hy]
  · intro he
    by_contra hx
    apply hn
    convert hU.preimage hd using 1
    ext y
    by_cases hy : y = x
    · subst y
      simp [he]
    · have e : ({x} : Set X) \ {y} = {x} := by
        ext z
        simp
        grind
      simp [e, hx, hy]

theorem OMA.solution : type_of% @OMA.S_mo_442191_c2.main := by
  intro X inst
  obtain ⟨t, ops, hc, ht⟩ := productExists X
  let _ : TopologicalSpace (Set X) := t
  have hsep : T2Space (Set X) := ht
  have forward : (∃ u : TopologicalSpace (Set X), Operations X u ∧ Singletons X u ∧
      @T0Space (Set X) u) → (∃ u : TopologicalSpace (Set X), Operations X u ∧
      Singletons X u ∧ Visible X u) := by
    rintro ⟨u, ho, hs, hu⟩
    let _ : TopologicalSpace (Set X) := u
    refine ⟨u, ho, hs, fun x h => singleton_ne_empty x ?_⟩
    exact (t0Space_iff_inseparable (Set X)).mp hu _ _ h
  have backward : DiscreteTopology X → ∃ u : TopologicalSpace (Set X),
      Operations X u ∧ Singletons X u ∧ @T0Space (Set X) u := by
    intro h
    exact ⟨t, ops, continuous_of_discreteTopology, inferInstance⟩
  have necessary : (∃ u : TopologicalSpace (Set X), Operations X u ∧
      Singletons X u ∧ Visible X u) → DiscreteTopology X := by
    rintro ⟨u, ho, hs, hv⟩
    exact forcesDiscrete u ho hs hv
  exact ⟨⟨t, ops, hc, ht⟩, ⟨necessary ∘ forward, backward⟩,
    ⟨necessary, forward ∘ backward⟩⟩
