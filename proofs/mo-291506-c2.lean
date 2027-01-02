import OMAStatements.S_mo_291506_c2
import Mathlib

namespace PfMO291506
open OMA.S_mo_291506_c2 CategoryTheory

lemma rlp_ofHoms {C : Type 1} [Category.{0} C] {ι : Type} {X Y : ι → C} (f : ∀ i, X i ⟶ Y i)
    {P Q : C} (g : P ⟶ Q) :
    (MorphismProperty.ofHoms f).rlp g ↔ ∀ i, HasLiftingProperty (f i) g := by
  constructor
  · intro h i
    exact h (f i) ⟨i⟩
  · rintro h _ _ _ ⟨i⟩
    exact h i

section prod
variable {B C : Type 1} [Category.{0} B] [Category.{0} C]

lemma lift_prod {X Y P Q : B × C} (a : X ⟶ Y) (c : P ⟶ Q)
    (h1 : HasLiftingProperty a.1 c.1) (h2 : HasLiftingProperty a.2 c.2) :
    HasLiftingProperty a c := by
  constructor
  intro u v sq
  have s1 : CommSq u.1 a.1 c.1 v.1 := ⟨congrArg (fun z => z.1) sq.w⟩
  have s2 : CommSq u.2 a.2 c.2 v.2 := ⟨congrArg (fun z => z.2) sq.w⟩
  exact ⟨⟨{ l := (s1.lift, s2.lift)
            fac_left := Prod.ext s1.fac_left s2.fac_left
            fac_right := Prod.ext s1.fac_right s2.fac_right }⟩⟩

lemma lift_fst {X Y P Q : B × C} (a : X ⟶ Y) (c : P ⟶ Q) [HasLiftingProperty a c]
    (h : ∀ u : X.1 ⟶ P.1, ∀ v : Y.1 ⟶ Q.1, ∃ (u' : X.2 ⟶ P.2) (v' : Y.2 ⟶ Q.2),
      u' ≫ c.2 = a.2 ≫ v') : HasLiftingProperty a.1 c.1 := by
  constructor
  intro u v sq
  obtain ⟨u', v', h'⟩ := h u v
  have s : CommSq (show X ⟶ P from (u, u')) a c (show Y ⟶ Q from (v, v')) :=
    ⟨Prod.ext sq.w h'⟩
  exact ⟨⟨{ l := s.lift.1
            fac_left := congrArg (fun z => z.1) s.fac_left
            fac_right := congrArg (fun z => z.1) s.fac_right }⟩⟩

lemma lift_snd {X Y P Q : B × C} (a : X ⟶ Y) (c : P ⟶ Q) [HasLiftingProperty a c]
    (h : ∀ u : X.2 ⟶ P.2, ∀ v : Y.2 ⟶ Q.2, ∃ (u' : X.1 ⟶ P.1) (v' : Y.1 ⟶ Q.1),
      u' ≫ c.1 = a.1 ≫ v') : HasLiftingProperty a.2 c.2 := by
  constructor
  intro u v sq
  obtain ⟨u', v', h'⟩ := h u v
  have s : CommSq (show X ⟶ P from (u', u)) a c (show Y ⟶ Q from (v', v)) :=
    ⟨Prod.ext h' sq.w⟩
  exact ⟨⟨{ l := s.lift.2
            fac_left := congrArg (fun z => z.2) s.fac_left
            fac_right := congrArg (fun z => z.2) s.fac_right }⟩⟩

lemma gen_prod [Limits.HasInitial B] [Limits.HasInitial C]
    (S : MorphismProperty B) (T : MorphismProperty C) (hS : GeneratedBySet S)
    (hT : GeneratedBySet T) :
    GeneratedBySet (pullbackClass (CategoryTheory.Prod.fst B C) (CategoryTheory.Prod.snd B C) S T) := by
  obtain ⟨ι, X, Y, f, rfl⟩ := hS
  obtain ⟨κ, X', Y', g, rfl⟩ := hT
  let K : ∀ s : ι ⊕ κ, (Sum.elim (fun i => (X i, ⊥_ C)) (fun j => (⊥_ B, X' j)) s : B × C) ⟶
      Sum.elim (fun i => (Y i, ⊥_ C)) (fun j => (⊥_ B, Y' j)) s := fun s =>
    match s with
    | Sum.inl i => CategoryTheory.Prod.mkHom (f i) (𝟙 (⊥_ C))
    | Sum.inr j => CategoryTheory.Prod.mkHom (𝟙 (⊥_ B)) (g j)
  refine ⟨ι ⊕ κ, _, _, K, ?_⟩
  ext U V u
  constructor
  · rintro ⟨h1, h2⟩ P Q c hc
    rw [rlp_ofHoms] at hc
    refine lift_prod u c (h1 c.1 ((rlp_ofHoms f c.1).2 fun i => ?_))
      (h2 c.2 ((rlp_ofHoms g c.2).2 fun j => ?_))
    · haveI := hc (Sum.inl i)
      exact lift_fst (K (Sum.inl i)) c fun _ _ =>
        ⟨Limits.initial.to _, Limits.initial.to _, Limits.initialIsInitial.hom_ext _ _⟩
    · haveI := hc (Sum.inr j)
      exact lift_snd (K (Sum.inr j)) c fun _ _ =>
        ⟨Limits.initial.to _, Limits.initial.to _, Limits.initialIsInitial.hom_ext _ _⟩
  · intro h
    constructor
    · intro P Q c hc
      rw [rlp_ofHoms] at hc
      let c' : (P, V.2) ⟶ (Q, V.2) := CategoryTheory.Prod.mkHom c (𝟙 V.2)
      haveI : HasLiftingProperty u c' := h c' ((rlp_ofHoms K c').2 fun s => by
        cases s with
        | inl i =>
          exact lift_prod _ _ (hc i) (show HasLiftingProperty (𝟙 (⊥_ C)) (𝟙 V.2) from inferInstance)
        | inr j =>
          exact lift_prod _ _ (show HasLiftingProperty (𝟙 (⊥_ B)) c from inferInstance)
            (show HasLiftingProperty (g j) (𝟙 V.2) from inferInstance))
      exact lift_fst u c' fun _ _ => ⟨u.2, 𝟙 _, rfl⟩
    · intro P Q c hc
      rw [rlp_ofHoms] at hc
      let c' : (V.1, P) ⟶ (V.1, Q) := CategoryTheory.Prod.mkHom (𝟙 V.1) c
      haveI : HasLiftingProperty u c' := h c' ((rlp_ofHoms K c').2 fun s => by
        cases s with
        | inl i =>
          exact lift_prod _ _ (show HasLiftingProperty (f i) (𝟙 V.1) from inferInstance)
            (show HasLiftingProperty (𝟙 (⊥_ C)) c from inferInstance)
        | inr j =>
          exact lift_prod _ _ (show HasLiftingProperty (𝟙 (⊥_ B)) (𝟙 V.1) from inferInstance)
            (hc j))
      exact lift_snd u c' fun _ _ => ⟨u.1, 𝟙 _, rfl⟩

end prod

variable {A B C : Type 1} [Category.{0} A] [Category.{0} B] [Category.{0} C]

/-- The class is a left lifting class. -/
lemma pull_llp (p : A ⥤ B) (q : A ⥤ C) [p.IsLeftAdjoint] [q.IsLeftAdjoint]
    (S : MorphismProperty B) (T : MorphismProperty C) :
    pullbackClass p q S.llp T.llp =
      (S.strictMap p.rightAdjoint ⊔ T.strictMap q.rightAdjoint).llp := by
  ext U V u
  constructor
  · rintro ⟨h1, h2⟩ P Q c hc
    rcases hc with hc | hc <;> rcases hc with ⟨hc⟩
    · exact ((Adjunction.ofIsLeftAdjoint p).hasLiftingProperty_iff _ _).1 (h1 _ hc)
    · exact ((Adjunction.ofIsLeftAdjoint q).hasLiftingProperty_iff _ _).1 (h2 _ hc)
  · intro h
    constructor
    · intro P Q c hc
      exact ((Adjunction.ofIsLeftAdjoint p).hasLiftingProperty_iff _ _).2 (h _ (Or.inl ⟨hc⟩))
    · intro P Q c hc
      exact ((Adjunction.ofIsLeftAdjoint q).hasLiftingProperty_iff _ _).2 (h _ (Or.inr ⟨hc⟩))

lemma pull_rlp (p : A ⥤ B) (q : A ⥤ C) [p.IsRightAdjoint] [q.IsRightAdjoint]
    (S : MorphismProperty B) (T : MorphismProperty C) (hS : RightClassOfSet S)
    (hT : RightClassOfSet T) : RightClassOfSet (pullbackClass p q S T) := by
  obtain ⟨ι, X, Y, f, rfl⟩ := hS
  obtain ⟨κ, X', Y', g, rfl⟩ := hT
  let K : ∀ s : ι ⊕ κ,
      Sum.elim (fun i => p.leftAdjoint.obj (X i)) (fun j => q.leftAdjoint.obj (X' j)) s ⟶
      Sum.elim (fun i => p.leftAdjoint.obj (Y i)) (fun j => q.leftAdjoint.obj (Y' j)) s := fun s =>
    match s with
    | Sum.inl i => p.leftAdjoint.map (f i)
    | Sum.inr j => q.leftAdjoint.map (g j)
  refine ⟨ι ⊕ κ, _, _, K, ?_⟩
  ext U V u
  rw [rlp_ofHoms]
  constructor
  · rintro ⟨h1, h2⟩ (i | j)
    · exact ((Adjunction.ofIsRightAdjoint p).hasLiftingProperty_iff _ _).2
        ((rlp_ofHoms f _).1 h1 i)
    · exact ((Adjunction.ofIsRightAdjoint q).hasLiftingProperty_iff _ _).2
        ((rlp_ofHoms g _).1 h2 j)
  · intro h
    exact ⟨(rlp_ofHoms f _).2 fun i =>
        ((Adjunction.ofIsRightAdjoint p).hasLiftingProperty_iff _ _).1 (h (Sum.inl i)),
      (rlp_ofHoms g _).2 fun j =>
        ((Adjunction.ofIsRightAdjoint q).hasLiftingProperty_iff _ _).1 (h (Sum.inr j))⟩

end PfMO291506

open OMA.S_mo_291506_c2 PfMO291506 CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_291506_c2.main := by
  refine ⟨fun B C _ _ _ _ S T => gen_prod S T, ?_, fun A B C _ _ _ p q _ _ S T => pull_rlp p q S T⟩
  rintro A B C _ _ _ p q _ _ _ _ ⟨ι, X, Y, f, rfl⟩ ⟨κ, X', Y', g, rfl⟩
  rw [pull_llp]
  exact ⟨inferInstance, inferInstance, inferInstance⟩
