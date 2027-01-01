import OMAStatements.S_mo_159344_c2
open OMA.S_mo_159344_c2

private theorem sizeStep {A B : Graph} (s : Step A B) : B.1 ≤ A.1 := by
  cases s with
  | rename e =>
    simpa using Fintype.card_le_of_surjective e e.surjective
  | vertex v e h =>
    simpa using Fintype.card_le_of_injective (fun i => (e i).val)
      (Subtype.val_injective.comp e.injective)
  | edge u v a e h =>
    simpa using Fintype.card_le_of_injective e e.injective
  | contract u v a f surj fiber h =>
    simpa using Fintype.card_le_of_surjective f surj

private theorem finiteMinors (F : Graph) : {X | Minor X F}.Finite := by
  let graphs := fun n : ℕ => Set.range (fun G : SimpleGraph (Fin n) => (⟨n,G⟩ : Graph))
  have hf : (⋃ n ∈ Set.Iic F.1, graphs n).Finite :=
    (Set.finite_Iic _).biUnion fun n _ => Set.finite_range _
  apply hf.subset
  intro X h
  change Relation.ReflTransGen Step F X at h
  have le : X.1 ≤ F.1 := by
    induction h with
    | refl => exact le_rfl
    | tail _ s ih => exact (sizeStep s).trans ih
  exact Set.mem_iUnion₂.mpr ⟨X.1, le, X.2, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_159344_c2.main := by
  classical
  intro F
  constructor
  · intro C hc Q
    constructor
    · intro force
      let upper := fun Y => ¬ ∃ N ∈ Q, ¬ C N ∧ Minor N Y
      have hu : ClosedClass upper := by
        intro X Y h hy
        rintro ⟨N, hn, neg, m⟩
        exact hy ⟨N, hn, neg, Relation.ReflTransGen.trans h m⟩
      have au : ∀ X ∈ Q, C X ↔ upper X := by
        intro X hx
        constructor
        · rintro cx ⟨N, _, neg, m⟩
          exact neg (hc N X m cx)
        · intro ux
          by_contra neg
          exact ux ⟨X, hx, neg, Relation.ReflTransGen.refl⟩
      let lower := fun X => ∃ P ∈ Q, C P ∧ Minor X P
      have hl : ClosedClass lower := by
        intro X Y h
        rintro ⟨P, hp, cp, m⟩
        exact ⟨P, hp, cp, Relation.ReflTransGen.trans m h⟩
      have al : ∀ X ∈ Q, C X ↔ lower X := by
        intro X hx
        constructor
        · exact fun cx => ⟨X, hx, cx, Relation.ReflTransGen.refl⟩
        · rintro ⟨P, _, cp, m⟩
          exact hc X P m cp
      exact ⟨not_not.mp (force upper hu au).1, (force lower hl al).2⟩
    · rintro ⟨⟨N, hn, neg, m⟩, cover⟩ D hd agree
      constructor
      · exact fun df => neg ((agree N hn).mpr (hd N F m df))
      · intro X hx
        obtain ⟨P, hp, cp, p⟩ := cover X hx
        exact hd X P p ((agree P hp).mp cp)
  · refine ⟨{X | Minor X F}, finiteMinors F, fun _ h => h, ?_⟩
    intro C hc
    constructor
    · intro ex D _ agree
      exact ⟨fun df => ex.1 ((agree F Relation.ReflTransGen.refl).mpr df),
        fun X hx => (agree X hx.1).mp (ex.2 X hx)⟩
    · exact fun force => force C hc (fun _ _ => Iff.rfl)
