import OMAStatements.S_mo_383941_c2

open CategoryTheory Bicategory Opposite
open scoped Pseudofunctor.StrongTrans
open OMA.S_mo_383941_c2

namespace IntervalExample

abbrev I := LocallyDiscrete Bool
abbrev Pt := LocallyDiscrete (Discrete Unit)

def last : I := ⟨true⟩
def star : Pt := ⟨⟨()⟩⟩

private theorem thin {a b : I} (f g : a ⟶ b) : f = g :=
  Discrete.ext (Subsingleton.elim _ _)

private theorem ptThin {a b : Pt} (f g : a ⟶ b) : f = g :=
  Discrete.ext (Subsingleton.elim _ _)

private theorem parallel (a : I) {f g : a ⟶ last} (u v : f ⟶ g) : u = v :=
  Subsingleton.elim _ _

private theorem boolThin {a b : Bool} (u v : a ⟶ b) : u = v :=
  Subsingleton.elim _ _

def toLast (a : I) : a ⟶ last :=
  ⟨homOfLE (show a.as ≤ true from le_top)⟩

/-- 在区间的最大元处取 lax slice，投影将它与区间 I 本身等同。 -/
def slice : Elements (Bicategory.yoneda.obj last) I where
  p := StrictPseudofunctor.id I
  elt := toLast
  objects := by
    constructor
    · intro a b h
      exact congrArg Sigma.fst h
    · rintro ⟨a, f⟩
      exact ⟨a, Sigma.ext rfl (heq_of_eq (thin _ _))⟩
  fibre {a b} f := eqToHom (thin (toLast a) (f ≫ toLast b))
  arrows := by
    intro a b
    constructor
    · intro f g _
      exact thin f g
    · rintro ⟨u, h⟩
      exact ⟨u, Sigma.ext rfl (heq_of_eq (parallel a _ _))⟩
  identity a := Sigma.ext rfl (heq_of_eq (parallel a _ _))
  composition {a b c} f g := Sigma.ext rfl (heq_of_eq (parallel a _ _))
  triangle {a b} {f g} _ := parallel a _ _
  lift f g α _ := ⟨α, rfl, fun _ _ => Subsingleton.elim _ _⟩

/-- 单点上的常值伪预层，取值为区间范畴 false ⟶ true。 -/
def diagram : Ptᵒᵖ ⥤ᵖ Cat.{0, 0} where
  obj _ := Cat.of Bool
  map _ := 𝟙 (Cat.of Bool)
  map₂ _ := 𝟙 _
  mapId _ := Iso.refl _
  mapComp _ _ := Iso.refl _
  map₂_whisker_left := by intros; ext; exact boolThin _ _
  map₂_whisker_right := by intros; ext; exact boolThin _ _
  map₂_associator := by intros; ext; exact boolThin _ _
  map₂_left_unitor := by intros; ext; exact boolThin _ _
  map₂_right_unitor := by intros; ext; exact boolThin _ _

def projection : StrictPseudofunctor I Pt where
  toPseudofunctor := ((Functor.const Bool).obj (Discrete.mk ())).toPseudofunctor
  map_id _ := rfl
  map_comp _ _ := rfl
  mapId_eq_eqToIso _ := by ext; exact Subsingleton.elim _ _
  mapComp_eq_eqToIso _ _ := by ext; exact Subsingleton.elim _ _

/-- 底双范畴为单点时，1-胞完全由纤维中的箭头决定。 -/
def total : Elements diagram I where
  p := projection
  elt a := a.as
  objects := by
    constructor
    · intro a b h
      exact LocallyDiscrete.ext (congrArg (fun z : Σ _ : Pt, Bool => z.2) h)
    · rintro ⟨⟨⟨⟨⟩⟩⟩, a⟩
      exact ⟨⟨a⟩, rfl⟩
  fibre f := f.as
  arrows := by
    intro a b
    constructor
    · intro f g _
      exact thin f g
    · rintro ⟨u, h⟩
      refine ⟨⟨h⟩, Sigma.ext (ptThin _ _) ?_⟩
      exact HEq.rfl
  identity a := Sigma.ext rfl (heq_of_eq (boolThin _ _))
  composition f g := Sigma.ext rfl (heq_of_eq (boolThin _ _))
  triangle _ := boolThin _ _
  lift f g α _ :=
    ⟨eqToHom (thin f g), Subsingleton.elim _ _, fun _ _ => Subsingleton.elim _ _⟩

/-- 若单点的 Hom 范畴与区间等价，两个端点的原像相同，从而产生反向箭头。 -/
private theorem impossible (X : Pt) (G : (star ⟶ X) ⥤ Bool) [G.IsEquivalence] : False := by
  have h := ptThin (G.objPreimage true) (G.objPreimage false)
  have k : true ⟶ false :=
    (G.objObjPreimageIso true).inv ≫ G.map (eqToHom h) ≫ (G.objObjPreimageIso false).hom
  exact (by decide : ¬ (true : Bool) ≤ false) (leOfHom k)

theorem notRepresentable : ¬ Representable diagram := by
  rintro ⟨X, η, h⟩
  exact @impossible X (η.app (op star)).toFunctor (h (op star))

end IntervalExample

open IntervalExample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_383941_c2.main) := by
  rintro ⟨T, hslice, hrep⟩
  have ht : T I last := hslice I last I slice last (Sigma.ext rfl (heq_of_eq (thin _ _)))
  exact notRepresentable ((hrep Pt diagram I total).mpr ⟨last, ht⟩)
