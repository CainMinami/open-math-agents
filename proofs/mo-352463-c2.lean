import OMAStatements.S_mo_352463_c2

open CategoryTheory CategoryTheory.Limits OMA.S_mo_352463_c2

namespace Comparison

variable {C : Type 1} [Category.{0} C] [HasZeroMorphisms C]

private theorem cancelQ {A B D T : C} {f : A ⟶ B} {q : B ⟶ D}
    (h : QuotientPair f q) {u v : D ⟶ T} (e : q ≫ u = q ≫ v) : u = v := by
  have hz : f ≫ (q ≫ v) = 0 := by rw [← Category.assoc, h.1, zero_comp]
  exact (h.2 T _ hz).unique e rfl

theorem oct : Octahedron C := by
  intro A B D F G H f g p q r hp hq hr
  obtain ⟨u, hu, _⟩ := hp.2 H (g ≫ r) (by rw [← Category.assoc, hr.1])
  obtain ⟨v, hv, _⟩ := hr.2 G q (by rw [Category.assoc, hq.1, comp_zero])
  refine ⟨u, v, hu, hv, cancelQ hp ?_, ?_⟩
  · rw [← Category.assoc, hu, Category.assoc, hv, hq.1, comp_zero]
  intro T t ht
  obtain ⟨w, hw, _⟩ := hq.2 T (r ≫ t) (by
    rw [← Category.assoc, ← hu, Category.assoc, ht, comp_zero])
  refine ⟨w, cancelQ hr (by rw [← Category.assoc, hv, hw]), ?_⟩
  intro z hz
  apply cancelQ hq
  rw [hw, ← hv, Category.assoc, hz]

private theorem descend {X Y Z A D T : C} {x : X ⟶ Z} {y : Y ⟶ Z}
    {p : Z ⟶ A} {r : A ⟶ D} (hp : QuotientPair x p)
    (hr : QuotientPair (y ≫ p) r) (t : Z ⟶ T) (hx : x ≫ t = 0) (hy : y ≫ t = 0) :
    ∃ w : D ⟶ T, (p ≫ r) ≫ w = t := by
  obtain ⟨u, hu, _⟩ := hp.2 T t hx
  obtain ⟨w, hw, _⟩ := hr.2 T u (by rw [Category.assoc, hu, hy])
  exact ⟨w, by rw [Category.assoc, hw, hu]⟩

theorem swap : Interchange C := by
  intro X Y Z A B D E x y p q r s hp hq hr hs
  obtain ⟨u, hu⟩ := descend hp hr (q ≫ s)
    (by rw [← Category.assoc, hs.1]) (by rw [← Category.assoc, hq.1, zero_comp])
  obtain ⟨v, hv⟩ := descend hq hs (p ≫ r)
    (by rw [← Category.assoc, hr.1]) (by rw [← Category.assoc, hp.1, zero_comp])
  have h₁ : u ≫ v = 𝟙 D := by
    apply cancelQ hr
    apply cancelQ hp
    rw [← Category.assoc p, ← Category.assoc p, ← Category.assoc, hu, hv, Category.comp_id]
  have h₂ : v ≫ u = 𝟙 E := by
    apply cancelQ hs
    apply cancelQ hq
    rw [← Category.assoc q, ← Category.assoc q, ← Category.assoc, hv, hu, Category.comp_id]
  refine ⟨⟨u, v, h₁, h₂⟩, hu, ?_⟩
  intro e he
  apply Iso.ext
  change e.hom = u
  apply cancelQ hr
  apply cancelQ hp
  rw [← Category.assoc, ← Category.assoc p r u, he, hu]

private theorem groupPair {W Z : Type} [Group W] [Group Z]
    (f : GrpCat.of W ⟶ GrpCat.of Z) (N : Subgroup Z) [N.Normal]
    (image : ∀ z : Z, z ∈ N ↔ ∃ w : W, f.hom w = z) :
    QuotientPair f (proj N) := by
  constructor
  · apply GrpCat.ext
    intro w
    exact (QuotientGroup.eq_one_iff (N := N) (f.hom w)).2 ((image _).2 ⟨w, rfl⟩)
  intro T t ht
  have hk : N ≤ t.hom.ker := by
    intro z hz
    obtain ⟨w, rfl⟩ := (image z).1 hz
    exact congrArg (fun a : GrpCat.of W ⟶ T => a.hom w) ht
  refine ⟨GrpCat.ofHom (QuotientGroup.lift N t.hom hk), ?_, ?_⟩
  · apply GrpCat.ext
    intro z
    rfl
  intro a ha
  apply GrpCat.ext
  intro z
  refine QuotientGroup.induction_on (s := N) z ?_
  intro b
  exact congrArg (fun k : GrpCat.of Z ⟶ T => k.hom b) ha

variable {Z : Type} [Group Z] (X Y : Subgroup Z) [X.Normal] [Y.Normal]

theorem first : QuotientPair (inc X) (proj X) := by
  apply groupPair
  intro z
  exact ⟨fun h => ⟨⟨z, h⟩, rfl⟩, by rintro ⟨w, rfl⟩; exact w.property⟩

theorem second : QuotientPair (inc Y ≫ proj X) (residual X Y) := by
  apply groupPair
  intro z
  constructor
  · rintro ⟨a, ha, h⟩
    exact ⟨⟨a, ha⟩, h⟩
  · rintro ⟨a, rfl⟩
    exact ⟨a.val, a.property, rfl⟩

omit [Y.Normal] in
theorem embed (h : X ⊓ Y = ⊥) : Mono (inc Y ≫ proj X) := by
  apply ConcreteCategory.mono_of_injective
  apply (MonoidHom.ker_eq_bot_iff (inc Y ≫ proj X).hom).mp
  apply le_bot_iff.mp
  intro a ha
  have hx : a.val ∈ X := (QuotientGroup.eq_one_iff (N := X) a.val).mp ha
  have hb : a.val ∈ X ⊓ Y := ⟨hx, a.property⟩
  rw [h] at hb
  exact Subgroup.mem_bot.mpr (Subtype.ext (Subgroup.mem_bot.mp hb))

omit [X.Normal] in
theorem nested (h : X ≤ Y) :
    QuotientPair (inc X ≫ proj Y) (𝟙 (GrpCat.of (Z ⧸ Y))) := by
  constructor
  · rw [Category.comp_id]
    apply GrpCat.ext
    intro a
    exact (QuotientGroup.eq_one_iff (N := Y) a.val).mpr (h a.property)
  intro T t _
  exact ⟨t, Category.id_comp _, fun u hu => (Category.id_comp u).symm.trans hu⟩

end Comparison

open Comparison

theorem OMA.solution : type_of% @OMA.S_mo_352463_c2.main := by
  refine ⟨fun C _ _ => ⟨oct, swap⟩, ?_⟩
  intro Z inst X Y nx ny
  refine ⟨first X, second X Y, swap _ _ _ _ _ _ (first X) (first Y)
    (second X Y) (second Y X), ?_, fun h => ⟨embed X Y h, embed Y X (inf_comm Y X |>.trans h)⟩⟩
  intro h
  have e := swap _ _ _ _ _ _ (first X) (first Y) (second X Y) (nested X Y h)
  rw [Category.comp_id] at e
  exact e
