import OMAStatements.S_mo_155817_c2
open CategoryTheory
namespace OMA.S_mo_155817_c2

variable {A B J K : Bi} {F G : A ⟶ B}

private def reparam (T : prod A J ⟶ B) (r : ∀ X, K.obj X → J.obj X)
    (hr : ∀ X Y (f : X ⟶ Y) t, r Y (K.map f t) = J.map f (r X t)) :
    prod A K ⟶ B where
  app X := ↾fun x => T.app X (x.1, r X x.2)
  naturality X Y f := by
    apply ConcreteCategory.hom_ext
    intro x
    change T.app Y (A.map f x.1, r Y (K.map f x.2)) = B.map f (T.app X (x.1, r X x.2))
    rw [hr]
    let z : (prod A J).obj X := (x.1, r X x.2)
    have h := ConcreteCategory.congr_hom (T.naturality f) z
    exact h

private def corner (T : prod A square ⟶ B) (i j : Fin 2) : A ⟶ B where
  app X := ↾fun a => T.app X (a, v i X.1, v j X.2)
  naturality X Y f := by
    apply ConcreteCategory.hom_ext
    intro a
    let z : (prod A square).obj X := (a, v i X.1, v j X.2)
    have h := ConcreteCategory.congr_hom (T.naturality f) z
    exact h

private theorem liftEdge (h : H F G ∨ V F G) : S F G := by
  rcases h with ⟨T,h₀,h₁⟩ | ⟨T,h₀,h₁⟩
  · exact ⟨reparam (K := square) T (fun _ t => t.1) (by intros; rfl), h₀, h₁⟩
  · exact ⟨reparam (K := square) T (fun _ t => t.2) (by intros; rfl), h₀, h₁⟩

private theorem paths (h : S F G) : Both F G := by
  obtain ⟨T,h₀,h₁⟩ := h
  let row (j : Fin 2) := reparam (K := horizontal) T
    (fun X t => (t, v j X.2)) (by intros; rfl)
  let col (i : Fin 2) := reparam (K := vertical) T
    (fun X t => (v i X.1, t)) (by intros; rfl)
  exact ⟨⟨corner T 1 0, ⟨row 0, h₀, by intros; rfl⟩, ⟨col 1, by intros; rfl, h₁⟩⟩,
    ⟨corner T 0 1, ⟨col 0, h₀, by intros; rfl⟩, ⟨row 1, by intros; rfl, h₁⟩⟩⟩

private theorem closure (h : Relation.EqvGen S F G) :
    Relation.EqvGen (fun f g => H f g ∨ V f g) F G := by
  induction h with
  | rel f g h =>
    obtain ⟨p,hp,pg⟩ := (paths h).1
    exact .trans f p g (.rel _ _ (.inl hp)) (.rel _ _ (.inr pg))
  | refl f => exact .refl f
  | symm f g _ ih => exact .symm f g ih
  | trans f g k _ _ ih jk => exact .trans f g k ih jk

/- 空心方形中的每个双单形至少有一个坐标恒定。 -/
private def rim : Bi where
  obj X := { t : I X.1 × I X.2 //
    (∃ i, t.1 = v i X.1) ∨ (∃ j, t.2 = v j X.2) }
  map f := ↾fun t => ⟨(f.1.unop ≫ t.val.1, f.2.unop ≫ t.val.2), by
    rcases t.property with ⟨i,h⟩ | ⟨j,h⟩
    · left; exact ⟨i, congrArg (fun u => f.1.unop ≫ u) h⟩
    · right; exact ⟨j, congrArg (fun u => f.2.unop ≫ u) h⟩⟩
  map_id _ := by apply ConcreteCategory.hom_ext; intro t; apply Subtype.ext; simp
  map_comp _ _ := by apply ConcreteCategory.hom_ext; intro t; rfl

private abbrev pt : Bi := (Functor.const D).obj Unit

private def point (i j : Fin 2) : pt ⟶ rim where
  app X := ↾fun _ => ⟨(v i X.1, v j X.2), Or.inl ⟨i,rfl⟩⟩
  naturality _ _ _ := by apply ConcreteCategory.hom_ext; intro x; rfl

private theorem alongRow (j : Fin 2) : H (point 0 j) (point 1 j) := by
  let T : prod pt horizontal ⟶ rim := {
    app := fun X => ↾fun x => ⟨(x.2, v j X.2), Or.inr ⟨j,rfl⟩⟩
    naturality := by intros; apply ConcreteCategory.hom_ext; intro x; rfl }
  exact ⟨T, by intros; rfl, by intros; rfl⟩

private theorem alongCol (i : Fin 2) : V (point i 0) (point i 1) := by
  let T : prod pt vertical ⟶ rim := {
    app := fun X => ↾fun x => ⟨(v i X.1, x.2), Or.inl ⟨i,rfl⟩⟩
    naturality := by intros; apply ConcreteCategory.hom_ext; intro x; rfl }
  exact ⟨T, by intros; rfl, by intros; rfl⟩

private abbrev one := Opposite.op (SimplexCategory.mk 1)
private abbrev X₁ : D := (one, one)
private def collapse (i : Fin 2) : X₁ ⟶ X₁ :=
  ((v i one).op, (v i one).op)

private theorem distinct : v 0 one ≠ v 1 one := by
  intro h
  have e : (0 : Fin 2) = 1 := congrArg (fun t : I one => t.toOrderHom 0) h
  exact absurd e (by decide)

private theorem noFill : ¬ S (point 0 0) (point 1 1) := by
  rintro ⟨T,h₀,h₁⟩
  let u : (prod pt square).obj X₁ := ((), 𝟙 _, 𝟙 _)
  let b := T.app X₁ u
  have e₀ : rim.map (collapse 0) b = (point 0 0).app X₁ () :=
    by
      have h := ConcreteCategory.congr_hom (T.naturality (collapse 0)) u
      refine h.symm.trans ?_
      change T.app X₁ ((), v 0 one ≫ 𝟙 _, v 0 one ≫ 𝟙 _) = _
      simp only [Category.comp_id]
      exact h₀ X₁ ()
  have e₁ : rim.map (collapse 1) b = (point 1 1).app X₁ () :=
    by
      have h := ConcreteCategory.congr_hom (T.naturality (collapse 1)) u
      refine h.symm.trans ?_
      change T.app X₁ ((), v 1 one ≫ 𝟙 _, v 1 one ≫ 𝟙 _) = _
      simp only [Category.comp_id]
      exact h₁ X₁ ()
  apply distinct
  rcases b.property with ⟨i,hi⟩ | ⟨j,hj⟩
  · let fst := fun x : rim.obj X₁ => x.val.1
    exact (congrArg fst e₀).symm.trans
      (((congrArg (fun t => v 0 one ≫ t) hi).trans
        (congrArg (fun t => v 1 one ≫ t) hi).symm).trans (congrArg fst e₁))
  · let snd := fun x : rim.obj X₁ => x.val.2
    exact (congrArg snd e₀).symm.trans
      (((congrArg (fun t => v 0 one ≫ t) hj).trans
        (congrArg (fun t => v 1 one ≫ t) hj).symm).trans (congrArg snd e₁))

end OMA.S_mo_155817_c2

open OMA.S_mo_155817_c2

theorem OMA.solution : type_of% @OMA.S_mo_155817_c2.main := by
  constructor
  · intro A B F G
    exact ⟨liftEdge, paths, closure, Relation.EqvGen.mono
      (fun _ _ h => liftEdge h) F G⟩
  · exact ⟨pt, rim, point 0 0, point 1 1,
      ⟨⟨point 1 0, alongRow 0, alongCol 1⟩, ⟨point 0 1, alongCol 0, alongRow 1⟩⟩, noFill⟩

