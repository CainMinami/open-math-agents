import OMAStatements.S_mo_371576_c2

open CategoryTheory Limits
namespace OMA.S_mo_371576_c2
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] {F G : C ⥤ D}

private theorem pseudo (a : ∀ X, F.obj X ⟶ G.obj X) :
    PseudoComponents F G a ↔
      ∀ (X Y : C) (f : X ⟶ Y), F.map f ≫ a Y = a X ≫ G.map f := by
  constructor
  · rintro ⟨η, h⟩ X Y f
    rw [← h, ← h]
    exact congrArg Discrete.as (LocallyDiscrete.eq_of_hom
      (η.naturality (show LocallyDiscrete.mk X ⟶ LocallyDiscrete.mk Y from ⟨f⟩)).hom)
  · intro h
    refine ⟨{
      app := fun X => ⟨a X.as⟩
      naturality := fun {X Y} f => eqToIso (Discrete.ext (h X.as Y.as f.as))
      naturality_naturality := by intros; apply Subsingleton.elim
      naturality_id := by intros; apply Subsingleton.elim
      naturality_comp := by intros; apply Subsingleton.elim
    }, fun _ => rfl⟩

private theorem uniqueFill (α : F ⟶ G) (h : AcrossAllSquares F G) :
    Nonempty (Fillings α) ∧ Subsingleton (Fillings α) := by
  have e := fun X Y (f : X ⟶ Y) => h X Y f _ _ (α.naturality f)
  refine ⟨⟨fun X Y f => ⟨(e X Y f).exists.choose, (e X Y f).exists.choose_spec⟩⟩, ⟨?_⟩⟩
  intro l m
  funext X Y f
  exact Subtype.ext ((e X Y f).unique (l X Y f).property (m X Y f).property)

private theorem extend {H : C ⥤ D} (α : F ⟶ G) (β : G ⟶ H)
    (l : Fillings α) (m : Fillings β)
    {J : Type 1} [Category.{0} J] (K : J ⥤ C) (s : Cocone K) :
    Nonempty (Extensions K s (α ≫ β)) ∧
    (AcrossAllSquares F H → Subsingleton (Extensions K s (α ≫ β))) := by
  let d := fun j => (l _ _ (s.ι.app j)).val
  have h (j : J) : d j ≫ G.map (s.ι.app j) = α.app s.pt :=
    (l _ _ (s.ι.app j)).property.2
  let w := fun j => (m _ _ (s.ι.app j)).val
  have hw (j : J) : G.map (s.ι.app j) ≫ w j = β.app (K.obj j) :=
    (m _ _ (s.ι.app j)).property.1
  have e (j : J) : d j ≫ β.app (K.obj j) = α.app s.pt ≫ w j := by
    rw [← hw j, ← Category.assoc, h]
  constructor
  · let c : (Functor.const J).obj (F.obj s.pt) ⟶ K ⋙ H := {
      app := fun j => d j ≫ β.app (K.obj j)
      naturality := by
        intro i j f
        change 𝟙 _ ≫ (d j ≫ β.app (K.obj j)) =
          (d i ≫ β.app (K.obj i)) ≫ H.map (K.map f)
        rw [Category.id_comp, e j, Category.assoc, ← β.naturality,
          ← hw j, ← Category.assoc (G.map _),
          ← G.map_comp, s.w, ← Category.assoc, h]
    }
    refine ⟨⟨c, fun j => ?_⟩⟩
    change F.map _ ≫ (d j ≫ β.app _) = α.app _ ≫ β.app _ ∧
      (d j ≫ β.app _) ≫ H.map _ = α.app _ ≫ β.app _
    constructor
    · rw [← Category.assoc, show F.map (s.ι.app j) ≫ d j = _ from
        (l _ _ (s.ι.app j)).property.1]
    · rw [Category.assoc, ← β.naturality, ← Category.assoc, h]
      rfl
  · intro ho
    constructor
    intro a b
    apply Subtype.ext
    apply NatTrans.ext
    funext j
    exact (ho _ _ (s.ι.app j) _ _ ((α ≫ β).naturality _)).unique
      (a.property j) (b.property j)

end OMA.S_mo_371576_c2

open OMA.S_mo_371576_c2

theorem OMA.solution : type_of% @OMA.S_mo_371576_c2.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro I E _ _ P Q
    refine ⟨fun a => pseudo a, ?_⟩
    intro α
    refine ⟨uniqueFill α, ?_⟩
    rintro R β ⟨l⟩ ⟨m⟩ J _ K s
    obtain ⟨⟨c⟩, hu⟩ := extend α β l m K s
    refine ⟨⟨c⟩, ?_, hu⟩
    intro _ _
    let b : Cone (K ⋙ R) := ⟨P.obj s.pt, c.val⟩
    refine ⟨colimit.desc (K ⋙ P) (P.mapCocone s) ≫ limit.lift (K ⋙ R) b, ?_⟩
    intro j
    rw [Category.assoc, limit.lift_π, colimit.ι_desc_assoc]
    exact (c.property j).1
  · let F := 𝟭 (Type)
    refine ⟨Type, Type, inferInstance, inferInstance, F, F, 𝟙 F,
      (pseudo _).2 (by intro X Y f; change f ≫ 𝟙 Y = 𝟙 X ≫ f; simp), ?_⟩
    rintro ⟨l⟩
    let d : Unit ⟶ Empty := (l Empty Unit (TypeCat.ofHom Empty.elim)).val
    exact (d ()).elim
  · let p : Bool ⟶ Unit := TypeCat.ofHom (fun _ => ())
    let d : Unit ⟶ Bool := TypeCat.ofHom (fun _ => false)
    refine ⟨Type, inferInstance, Bool, Unit, Bool, Unit, p, p, p ≫ d, 𝟙 _, rfl,
      ⟨d, ⟨rfl, rfl⟩, ?_⟩, ?_⟩
    · intro e he
      ext x
      cases x
      exact congrArg (fun k : Bool ⟶ Bool => k false) he.1
    · intro h
      obtain ⟨e, he, _⟩ := h (𝟙 _) (𝟙 _) (by simp)
      have a : e () = false := congrArg (fun k : Bool ⟶ Bool => k false) he.1
      have b : e () = true := congrArg (fun k : Bool ⟶ Bool => k true) he.1
      exact Bool.false_ne_true (a.symm.trans b)
