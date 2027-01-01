import OMAStatements.S_mo_248638_c2

open CategoryTheory CategoryTheory.Limits OMA.S_mo_248638_c2

namespace PenonProof

variable {C : Type 1} [Category.{0} C] [HasFiniteProducts C]
  {M N A B E : C} {f : M ⟶ N} {I : Infinitesimals C}

lemma tangent_iff : TangentPullback I f ↔
    ∀ (X : C) (p : X ⟶ M), Function.Bijective (differential I f p) := by
  constructor
  · intro h X p
    constructor
    · intro a b e
      have he : a.val ≫ f = b.val ≫ f := congrArg Subtype.val e
      apply Subtype.ext
      exact (h X p (b.val ≫ f) (by rw [← Category.assoc, b.property])).unique
        ⟨a.property, he⟩ ⟨b.property, rfl⟩
    · intro q
      obtain ⟨t, ⟨ht, et⟩, _⟩ := h X p q.val q.property
      exact ⟨⟨t, ht⟩, Subtype.ext et⟩
  · intro h X p q e
    obtain ⟨t, ht⟩ := (h X p).surjective ⟨q, e⟩
    refine ⟨t.val, ⟨t.property, congrArg Subtype.val ht⟩, ?_⟩
    intro s hs
    have eq : (⟨s, hs.1⟩ : Tangent I p) = t :=
      (h X p).injective ((Subtype.ext hs.2).trans ht.symm)
    exact congrArg Subtype.val eq

lemma origin_along (I : Infinitesimals C) (X : C) (n : ℕ) (i : Fin n) :
    origin I X 1 ≫ along I X n i = origin I X n := by
  apply prod.hom_ext <;> simp [origin, along, I.zero_axis]

/-- Lift on each axis, glue in M, and test the image by uniqueness in N. -/
lemma block (hm : Microlinear I M) (hn : Microlinear I N)
    (h : TangentPullback I f) (X : C) (n : ℕ) : Lifts f (origin I X n) := by
  intro p q e
  have eq (i : Fin n) : origin I X 1 ≫ along I X n i ≫ q = p ≫ f := by
    rw [← Category.assoc, origin_along, e]
  choose v hv using fun i => (h X p (along I X n i ≫ q) (eq i)).exists
  have glue := hm X n p v (fun i => (hv i).1)
  obtain ⟨t, ht⟩ := glue.exists
  refine ⟨t, ⟨ht.1, ?_⟩, ?_⟩
  · apply (hn X n (p ≫ f) (fun i => along I X n i ≫ q) eq).unique
    · refine ⟨by rw [← Category.assoc, ht.1], ?_⟩
      intro i
      rw [← Category.assoc, ht.2 i, (hv i).2]
    · exact ⟨e, fun _ => rfl⟩
  · intro s hs
    refine glue.unique ⟨hs.1, ?_⟩ ht
    intro i
    refine (h X p _ (eq i)).unique ⟨?_, ?_⟩ (hv i)
    · rw [← Category.assoc, origin_along, hs.1]
    · rw [Category.assoc, hs.2]

omit [HasFiniteProducts C] in
lemma compose {u : A ⟶ B} {v : B ⟶ E} (hu : Lifts f u) (hv : Lifts f v) :
    Lifts f (u ≫ v) := by
  intro p q e
  rw [Category.assoc] at e
  have first := hu p (v ≫ q) e
  obtain ⟨r, hr⟩ := first.exists
  have second := hv r q hr.2.symm
  obtain ⟨s, hs⟩ := second.exists
  refine ⟨s, ⟨by rw [Category.assoc, hs.1, hr.1], hs.2⟩, ?_⟩
  intro t ht
  refine second.unique ⟨first.unique ⟨?_, ?_⟩ hr, ht.2⟩ hs
  · rw [← Category.assoc, ht.1]
  · rw [Category.assoc, ht.2]

lemma all_products (hm : Microlinear I M) (hn : Microlinear I N)
    (h : TangentPullback I f) : OneEtale I f := by
  intro X ns
  induction ns generalizing X with
  | nil =>
    change Lifts f (𝟙 X)
    intro p q e
    rw [Category.id_comp] at e
    exact ⟨p, ⟨Category.id_comp p, e.symm⟩, fun t ht => (Category.id_comp t).symm.trans ht.1⟩
  | cons n ns ih =>
    exact compose (block hm hn h X n) (ih (X ⨯ I.D n))

lemma pointed (h : OneEtale I f) : PointedSquares I f := by
  intro X js ks u hu p q e
  have base := h X ks (atZero I X js ≫ p) q (by rw [← hu, Category.assoc, e, Category.assoc])
  obtain ⟨t, ht⟩ := base.exists
  refine ⟨t, ⟨?_, ht.2⟩, ?_⟩
  · apply (h X js (atZero I X js ≫ p) (u ≫ q) (by rw [e, Category.assoc])).unique
    · exact ⟨by rw [← Category.assoc, hu, ht.1], by rw [Category.assoc, ht.2]⟩
    · exact ⟨rfl, e.symm⟩
  · intro s hs
    exact base.unique ⟨by rw [← hu, Category.assoc, hs.1], hs.2⟩ ht

end PenonProof

theorem OMA.solution : type_of% @OMA.S_mo_248638_c2.main := by
  intro C inst prods I M N f hm hn
  refine ⟨PenonProof.tangent_iff, ⟨PenonProof.all_products hm hn, ?_⟩,
    ⟨PenonProof.pointed, ?_⟩⟩
  · intro h X
    have hh := h X [1]
    change Lifts f (origin I X 1 ≫ 𝟙 (X ⨯ I.D 1)) at hh
    rw [Category.comp_id] at hh
    exact hh
  · intro h X ns
    exact h X [] ns (atZero I X ns) (Category.id_comp _)
