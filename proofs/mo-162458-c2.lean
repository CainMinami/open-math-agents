import OMAStatements.S_mo_162458_c2

open MeasureTheory Set OMA.S_mo_162458_c2

private def firstSide {X : Type} (P Q : ℕ → Set X) : Set X :=
  ⋃ i, P i \ (⋃ j : Fin i, Q j.val)

private theorem side_mem {X : Type} (P Q : ℕ → Set X) (x : X) :
    x ∈ firstSide P Q ↔ ∃ i, x ∈ P i ∧ ∀ j < i, x ∉ Q j := by
  simp [firstSide, Fin.exists_iff]

theorem OMA.solution : type_of% @OMA.S_mo_162458_c2.main := by
  classical
  intro n T
  constructor
  · rintro ⟨A,B,C,mA,mB,_,ab,_,_,cov,ta,tb,z⟩
    have p : T ⁻¹' A = B := by
      rw [← tb, Set.preimage_image_eq _ T.injective]
    have q : T ⁻¹' B = A := by
      rw [← ta, Set.preimage_image_eq _ T.injective]
    have pa (x) : T x ∈ A ↔ x ∈ B := Set.ext_iff.mp p x
    have pb (x) : T x ∈ B ↔ x ∈ A := Set.ext_iff.mp q x
    refine ⟨fun _ => A, fun _ => ⟨mA, p.symm ▸ mB, fun x => (pa _).trans (pb x)⟩,
      measure_mono_null ?_ z⟩
    intro x hx
    have h : x ∈ A ↔ x ∈ B := (hx 0).trans (pa x)
    have u : x ∈ A ∪ B ∪ C := cov.symm ▸ mem_univ x
    rcases u with (a|b)|c
    · exact (disjoint_left.mp ab a (h.mp a)).elim
    · exact (disjoint_left.mp ab (h.mpr b) b).elim
    · exact c
  · rintro ⟨D,m,z⟩
    let P := fun i => D i \ (T ⁻¹' D i)
    let Q := fun i => (T ⁻¹' D i) \ D i
    let C := {x | ∀ i, x ∈ D i ↔ T x ∈ D i}
    have mp' (i) : NullMeasurableSet (P i) (leb n) := (m i).1.diff (m i).2.1
    have mq (i) : NullMeasurableSet (Q i) (leb n) := (m i).2.1.diff (m i).1
    have tp (x i) : T x ∈ P i ↔ x ∈ Q i := by
      simp only [P,Q,mem_sdiff,mem_preimage,(m i).2.2 x]
    have tq (x i) : T x ∈ Q i ↔ x ∈ P i := by
      simp only [P,Q,mem_sdiff,mem_preimage,(m i).2.2 x]
    refine ⟨firstSide P Q, firstSide Q P, C,
      NullMeasurableSet.iUnion fun i => (mp' i).diff
        (NullMeasurableSet.iUnion fun j : Fin i => mq j.val),
      NullMeasurableSet.iUnion fun i => (mq i).diff
        (NullMeasurableSet.iUnion fun j : Fin i => mp' j.val),
      NullMeasurableSet.of_null z, ?_, ?_, ?_, ?_, ?_, ?_, z⟩
    · apply disjoint_left.mpr
      intro x a b
      obtain ⟨i,hi,u⟩ := (side_mem _ _ _).mp a
      obtain ⟨j,hj,v⟩ := (side_mem _ _ _).mp b
      rcases lt_trichotomy i j with h|rfl|h
      · exact v i h hi
      · exact hi.2 hj.1
      · exact u j h hj
    · apply disjoint_left.mpr
      intro x a c
      obtain ⟨i,hi,_⟩ := (side_mem _ _ _).mp a
      exact hi.2 ((c i).mp hi.1)
    · apply disjoint_left.mpr
      intro x b c
      obtain ⟨i,hi,_⟩ := (side_mem _ _ _).mp b
      exact hi.2 ((c i).mpr hi.1)
    · apply eq_univ_of_forall
      intro x
      by_cases h : ∃ i, x ∈ P i ∨ x ∈ Q i
      · left
        rcases Nat.find_spec h with a|b
        · exact Or.inl ((side_mem _ _ _).mpr ⟨_,a,fun j hj q =>
            Nat.find_min h hj (Or.inr q)⟩)
        · exact Or.inr ((side_mem _ _ _).mpr ⟨_,b,fun j hj p =>
            Nat.find_min h hj (Or.inl p)⟩)
      · right
        intro i
        exact ⟨fun a => Classical.byContradiction fun b => h ⟨i,Or.inl ⟨a,b⟩⟩,
          fun b => Classical.byContradiction fun a => h ⟨i,Or.inr ⟨b,a⟩⟩⟩
    · ext y
      obtain ⟨x,rfl⟩ := T.surjective y
      rw [T.injective.mem_set_image, side_mem, side_mem]
      simp only [tp,tq]
    · ext y
      obtain ⟨x,rfl⟩ := T.surjective y
      rw [T.injective.mem_set_image, side_mem, side_mem]
      simp only [tp,tq]
