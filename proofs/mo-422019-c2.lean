import OMAStatements.S_mo_422019_c2

open CategoryTheory OMA.S_mo_422019_c2

namespace OMA.S_mo_422019_c2

variable {C : Type 1} [Category.{0} C] {H V : MorphismProperty C}

private theorem wideOf (a : IsHomotopical H) : Wide H := by
  refine ⟨a.1, ?_⟩
  intro A B D f g hf hg
  simpa using (a.2 f (𝟙 B) g (by simpa) (by simpa)).2.2.2

private theorem squares (a : Wide H) (b : Wide V) : HorelDouble H V := by
  refine ⟨a, b, ?_, ?_, ?_, ?_⟩
  · intro A B f
    exact ⟨fun p => p.1, fun hf => ⟨hf, hf, b.1 A, b.1 B, by simp⟩⟩
  · intro A B f
    exact ⟨fun p => p.2.2.1, fun hf => ⟨a.1 A, a.1 B, hf, hf, by simp⟩⟩
  · intro A B D E F G t u d c l m r p q
    refine ⟨a.2 t u p.1 q.1, a.2 d c p.2.1 q.2.1, p.2.2.1, q.2.2.2.1, ?_⟩
    rw [Category.assoc, q.2.2.2.2, ← Category.assoc, p.2.2.2.2, Category.assoc]
  · intro A B D E F G t m d l r s q x y
    refine ⟨x.1, y.2.1, b.2 l s x.2.2.1 y.2.2.1, b.2 r q x.2.2.2.1 y.2.2.2.1, ?_⟩
    rw [← Category.assoc, x.2.2.2.2, Category.assoc, y.2.2.2.2, Category.assoc]

end OMA.S_mo_422019_c2

theorem OMA.solution : type_of% @OMA.S_mo_422019_c2.main := by
  intro C inst H V hn vn a b
  let W : MorphismProperty C := fun _ _ f => Generated H V f
  have h : H ≤ W := fun _ _ _ p => Generated.edge (.inl p)
  have v : V ≤ W := fun _ _ _ p => Generated.edge (.inr p)
  refine ⟨squares (wideOf a) (wideOf b), W, fun _ => Iff.rfl, ?_,
    lt_of_le_not_ge h (fun e => vn (v.trans e)),
    lt_of_le_not_ge v (fun e => hn (h.trans e)), ?_⟩
  · refine ⟨fun X => Generated.edge (.inl (a.1 X)), ?_⟩
    intro A B D E f g k p q
    exact ⟨Generated.first f g k p q, Generated.middle f g k p q,
      Generated.last f g k p q, Generated.triple f g k p q⟩
  · intro U u hu vu A B f p
    change Generated H V f at p
    induction p with
    | edge e => exact e.elim (hu _) (vu _)
    | first f g k _ _ i j => exact (u.2 f g k i j).1
    | middle f g k _ _ i j => exact (u.2 f g k i j).2.1
    | last f g k _ _ i j => exact (u.2 f g k i j).2.2.1
    | triple f g k _ _ i j => exact (u.2 f g k i j).2.2.2
