-- corrects: mo-383887
import Mathlib

/-!
Describing the points of a glued topos, https://mathoverflow.net/questions/383887
Credit: @Harry-Jing

What the source asks. For a geometric morphism f : X → Y of topoi, the open mapping cylinder M_f is the topos whose
category of sheaves is the Artin gluing of the direct image functor f_*. What exactly does M_f classify, that is, what
are the generalized points W → M_f, for an arbitrary f, in the style of: a point of the scone of X is an open U of W
together with a point W/U → X?

What this edition states. It is the question itself, for Grothendieck topoi, with its answer. For all Grothendieck
topoi X, Y, W and every geometric morphism f : X → Y, the category of geometric morphisms W → M_f is equivalent to
the category of the following data: an open U of W (a subterminal object), a point y : W → Y, a point x : W/U → X, and
an isomorphism between f after x and the restriction of y to W/U. So M_f classifies the squares from (W/U → W) to
(X → Y) that commute up to a specified isomorphism, with U allowed to vary. It is also shown that the
equivalence is the expected one: y is the given point followed by the retraction M_f → Y, U is the pullback of
the open subtopos X of M_f, and x is the restriction of the given point to W/U.

Whose result. The answer is the description that Mamuka Jibladze proposed in the comments of the question as what one
would expect; the thread contains no proof of it, and a later comment there doubts it, asking for the point of Y to be
defined only on the closed complement of U. The proof in the companion file is our own and confirms the proposal.

What the earlier statement got wrong. It was about finitary distributive lattices with hand-made operations; no
topos and no geometric morphism appeared in it.

What is NOT covered. The closed mapping cylinder, about which the question is also curious at its end; topoi over a
base other than sets; and the fact, recalled in the question and used here as the definition of M_f, that the pushout
of X × S and Y along X is the Artin gluing of f_*.

Conventions. A Grothendieck topos is a category equivalent to the category of sheaves of sets on a small site. A
geometric morphism W → E is recorded by its inverse image functor E ⥤ W, a functor that preserves finite limits and
has a right adjoint; morphisms between geometric morphisms are the natural transformations of inverse images. The
slice W/U is Over U, and the inclusion of the open subtopos W/U into W has inverse image Over.star U, which sends Z to
the projection U × Z → U.
-/

namespace OMA.S_mo_383887_c2

open CategoryTheory Limits

universe v u₁ u₂ u₃

/-- A Grothendieck topos: a category equivalent to the category of sheaves of sets on a small site. -/
class IsGrothendieckTopos (E : Type u₁) [Category.{v} E] : Prop where
  /-- There is a small site whose category of sheaves of sets is equivalent to `E`. -/
  exists_site : ∃ (C : Type v) (_ : SmallCategory C) (J : GrothendieckTopology C),
    Nonempty (E ≌ Sheaf J (Type v))

/-- A Grothendieck topos has finite limits. -/
instance hasFiniteLimits_of_topos (E : Type u₁) [Category.{v} E] [h : IsGrothendieckTopos E] :
    HasFiniteLimits E :=
  ⟨fun K _ _ => by
    obtain ⟨C, _, J, ⟨e⟩⟩ := h.exists_site
    exact Adjunction.hasLimitsOfShape_of_equivalence e.functor⟩

/-- A Grothendieck topos has an initial object. -/
instance hasInitial_of_topos (E : Type u₁) [Category.{v} E] [h : IsGrothendieckTopos E] :
    HasInitial E := by
  obtain ⟨C, _, J, ⟨e⟩⟩ := h.exists_site
  have : HasColimitsOfShape (Discrete PEmpty.{1}) (Sheaf J (Type v)) :=
    hasColimitsOfShape_of_reflective (sheafToPresheaf J (Type v))
  exact Adjunction.hasColimitsOfShape_of_equivalence e.functor

/-- A geometric morphism `X → Y`: an adjunction between an inverse image functor `f^* : Y ⥤ X` and a direct image
functor `f_* : X ⥤ Y`, where `f^*` preserves finite limits. -/
structure GeometricMorphism (X : Type u₁) [Category.{v} X] (Y : Type u₂) [Category.{v} Y] where
  /-- The inverse image functor `f^*`. -/
  inverseImage : Y ⥤ X
  /-- The direct image functor `f_*`. -/
  directImage : X ⥤ Y
  /-- The inverse image is left adjoint to the direct image. -/
  adj : inverseImage ⊣ directImage
  /-- The inverse image is left exact. -/
  lex : PreservesFiniteLimits inverseImage

/-- The functors `E ⥤ W` that are inverse images of geometric morphisms `W → E`: they preserve finite limits and have
a right adjoint. -/
def isInverseImage (E : Type u₁) [Category.{v} E] (W : Type u₂) [Category.{v} W] : ObjectProperty (E ⥤ W) :=
  fun F => PreservesFiniteLimits F ∧ F.IsLeftAdjoint

/-- The category of geometric morphisms `W → E`, that is, of generalized points of `E` at stage `W`. Objects are
given by their inverse image functors `E ⥤ W`, morphisms are natural transformations of inverse images. -/
abbrev Points (W : Type u₂) [Category.{v} W] (E : Type u₁) [Category.{v} E] :=
  (isInverseImage E W).FullSubcategory

section Cylinder

variable {X : Type u₁} [Category.{v} X] {Y : Type u₂} [Category.{v} Y] (f : GeometricMorphism X Y)

/-- The open mapping cylinder `M_f` of `f : X → Y`, as a category of sheaves: the Artin gluing of `f_*`. Its objects
are the triples of an object `B` of `Y`, an object `A` of `X` and a morphism `B ⟶ f_* A`. -/
abbrev OpenMappingCylinder := Comma (𝟭 Y) f.directImage

/-- The inverse image of the retraction `M_f → Y`: it sends `B` to `(B, f^* B)` with the unit `B ⟶ f_* f^* B`. -/
def retraction : Y ⥤ OpenMappingCylinder f where
  obj B := { left := B, right := f.inverseImage.obj B, hom := f.adj.unit.app B }
  map g := { left := g, right := f.inverseImage.map g, w := f.adj.unit.naturality g }

/-- The subterminal object `(0, 1)` of `M_f`, which is the open subtopos `X` of `M_f`. -/
noncomputable def openPart [HasInitial Y] [HasTerminal X] : OpenMappingCylinder f where
  left := ⊥_ Y
  right := ⊤_ X
  hom := initial.to _

variable (W : Type u₃) [Category.{v} W] [HasBinaryProducts W]

/-- A square from the open inclusion `W/U → W` to `f : X → Y`, commuting up to a specified isomorphism: an open `U`
of `W`, a point `y : W → Y`, a point `x : W/U → X`, and an isomorphism between `f` after `x` and `y` restricted to
`W/U`. -/
structure OpenSquare where
  /-- The open `U` of `W`. -/
  U : W
  /-- `U` is an open of `W`: a subterminal object. -/
  isSubterminal : IsSubterminal U
  /-- The point `W → Y`. -/
  y : Points W Y
  /-- The point `W/U → X`. -/
  x : Points (Over U) X
  /-- The isomorphism between the two composites `W/U → Y`, written for inverse images: for every `B` in `Y`, the
  object `x^* (f^* B)` of `W/U` is isomorphic to the restriction `U × y^* B` of `y^* B`. -/
  iso : f.inverseImage ⋙ x.obj ≅ y.obj ⋙ Over.star U

variable {f W}

/-- For a square and an object `B` of `Y`, the map `x^* (f^* B) ⟶ y^* B` in `W` underlying the isomorphism of the
square: the isomorphism `x^* (f^* B) ≅ U × y^* B` followed by the projection. -/
noncomputable def OpenSquare.toY (p : OpenSquare f W) (B : Y) :
    (p.x.obj.obj (f.inverseImage.obj B)).left ⟶ p.y.obj.obj B :=
  (p.iso.hom.app B).left ≫ (prod.snd : p.U ⨯ p.y.obj.obj B ⟶ p.y.obj.obj B)

/-- A morphism of such squares: an inclusion `U ⟶ U'`, a morphism `y^* ⟶ y'^*`, and a morphism from `x^*` to `x'^*`
over `U ⟶ U'` (being over it is automatic, as `U'` is subterminal), which are compatible with the isomorphisms of the
two squares on every `x^* (f^* B)`. -/
structure OpenSquare.Hom (p q : OpenSquare f W) where
  /-- The inclusion of opens. -/
  onU : p.U ⟶ q.U
  /-- The morphism between the points of `Y`. -/
  onY : p.y.obj ⟶ q.y.obj
  /-- The morphism between the points of `X`, over the inclusion of opens. -/
  onX : p.x.obj ⋙ Over.forget p.U ⟶ q.x.obj ⋙ Over.forget q.U
  /-- Compatibility with the isomorphisms of the two squares. -/
  comm : ∀ B : Y, p.toY B ≫ onY.app B = onX.app (f.inverseImage.obj B) ≫ q.toY B

/-- The category of squares from open inclusions `W/U → W` to `f : X → Y`, with componentwise composition. -/
instance : Category (OpenSquare f W) where
  Hom := OpenSquare.Hom
  id p :=
    { onU := 𝟙 _
      onY := 𝟙 _
      onX := 𝟙 _
      comm := fun B => (Category.comp_id (p.toY B)).trans (Category.id_comp (p.toY B)).symm }
  comp a b :=
    { onU := a.onU ≫ b.onU
      onY := a.onY ≫ b.onY
      onX := a.onX ≫ b.onX
      comm := fun B =>
        (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ b.onY.app B) (a.comm B)).trans
          ((Category.assoc _ _ _).trans ((congrArg (fun t => a.onX.app _ ≫ t) (b.comm B)).trans
            (Category.assoc _ _ _).symm))) }
  id_comp a := by cases a; simp only [Category.id_comp]
  comp_id a := by cases a; simp only [Category.comp_id]
  assoc a b c := by cases a; cases b; cases c; simp only [Category.assoc]

end Cylinder

/-- The open mapping cylinder `M_f` of a geometric morphism `f : X → Y` of Grothendieck topoi classifies the squares
from an open inclusion `W/U → W` to `f`, commuting up to a specified isomorphism. For every Grothendieck topos `W`
there is an equivalence from the category of geometric morphisms `P : W → M_f` to the category of such squares, under
which `P` goes to the square where `y` is `P` followed by the retraction `M_f → Y`, where `U` is the inverse image of
the open part `X` of `M_f`, and where `x` followed by the inclusion `X → M_f` (whose inverse image is the projection
`Comma.snd`) is the restriction of `P` to `W/U`. -/
theorem main :
    ∀ {X : Type u₁} [Category.{v} X] [IsGrothendieckTopos X]
      {Y : Type u₂} [Category.{v} Y] [IsGrothendieckTopos Y] (f : GeometricMorphism X Y)
      (W : Type u₃) [Category.{v} W] [IsGrothendieckTopos W],
    ∃ e : Points W (OpenMappingCylinder f) ≌ OpenSquare f W,
      ∀ P : Points W (OpenMappingCylinder f),
        Nonempty ((e.functor.obj P).y.obj ≅ retraction f ⋙ P.obj) ∧
        Nonempty ((e.functor.obj P).U ≅ P.obj.obj (openPart f)) ∧
        Nonempty (Comma.snd (𝟭 Y) f.directImage ⋙ (e.functor.obj P).x.obj ≅
          P.obj ⋙ Over.star (e.functor.obj P).U) := by sorry

end OMA.S_mo_383887_c2
