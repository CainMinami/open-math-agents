import OMAStatements.S_mo_481252_c2

open CategoryTheory CategoryTheory.Limits Opposite

namespace OMA.S_mo_481252_c2

variable {C : Type} [SmallCategory C] (J : GrothendieckTopology C)

private def emptyObj : Sheaf J (Type 0) where
  obj := {
    obj := fun U => PLift (⊥ ∈ J U.unop)
    map := fun f => ↾fun h => PLift.up (J.pullback_stable f.unop h.down)
    map_id := by intros; ext; apply Subsingleton.elim
    map_comp := by intros; ext; apply Subsingleton.elim }
  property := by
    apply (isSheaf_iff_isSheaf_of_type _ _).2
    intro U S hS x _
    refine ⟨PLift.up (J.transitive hS ⊥ ?_), ?_, ?_⟩
    · intro V f hf
      exact (x f hf).down
    · intro V f hf
      exact Subsingleton.elim _ _
    · intro t _
      exact Subsingleton.elim _ _

private theorem singleSection (A : Sheaf J (Type 0)) (U : C) (h : ⊥ ∈ J U) :
    ∃! _ : A.obj.obj (op U), True := by
  obtain ⟨x, _, hx⟩ := (isSheaf_iff_isSheaf_of_type _ _).1 A.property _ h
    (by intro V f hf; cases hf) (by intro V W Z f g i j hf; cases hf)
  exact ⟨x, trivial, fun y _ => hx y (by intro V f hf; cases hf)⟩

private theorem initialTest (A : Sheaf J (Type 0)) :
    Nonempty (IsInitial A) ↔ ∀ U : C, A.obj.obj (op U) → ⊥ ∈ J U := by
  constructor
  · rintro ⟨h⟩ U x
    exact ((h.to (emptyObj J)).hom.app (op U) x).down
  intro h
  refine ⟨IsInitial.ofUniqueHom (fun B => ⟨{
    app := fun U => ↾fun x => (singleSection J B U.unop (h _ x)).exists.choose
    naturality := ?_ }⟩) ?_⟩
  · intro U V f
    ext x
    exact (singleSection J B V.unop (h _ (A.obj.map f x))).unique trivial trivial
  · intro B f
    apply Sheaf.hom_ext
    ext U x
    exact (singleSection J B U.unop (h _ x)).unique trivial trivial

private theorem strict (A B : Sheaf J (Type 0)) (f : A ⟶ B)
    (h : Nonempty (IsInitial B)) : Nonempty (IsInitial A) :=
  (initialTest J A).2 fun U x => (initialTest J B).1 h U (f.hom.app _ x)

end OMA.S_mo_481252_c2

open OMA.S_mo_481252_c2

theorem OMA.solution : type_of% @OMA.S_mo_481252_c2.main := by
  intro C D _ _ J K F _ L _ adj
  let R := F.sheafPushforwardContinuous (Type 0) J K
  have e : Nonempty (IsInitial (emptyObj K)) :=
    (initialTest K _).2 fun _ x => x.down
  have test : (∀ U : C, ⊥ ∈ K (F.obj U) → ⊥ ∈ J U) ↔
      ∀ B : Sheaf K (Type 0), Nonempty (IsInitial B) → Nonempty (IsInitial (R.obj B)) := by
    constructor
    · intro h B hB
      exact (initialTest J _).2 fun U x => h U ((initialTest K B).1 hB _ x)
    · intro h U hU
      exact (initialTest J _).1 (h _ e) U (PLift.up hU)
  refine ⟨test, test.trans ?_⟩
  constructor
  · intro h A hA
    exact strict J _ _ (adj.unit.app A) (h _ hA)
  · intro h B hB
    exact h _ (strict K _ _ (adj.counit.app B) hB)
