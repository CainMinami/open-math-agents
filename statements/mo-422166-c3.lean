-- corrects: mo-422166-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/422166/constructing-new-categories-by-adding-structure

The missing uniqueness is relative to the chosen unit and tensor objects and their
comparison isomorphisms. There is an exact criterion: the transported tensor on maps,
associator, and unitors must lie in the image of the faithful functor. No upstairs
coherence laws are required as input. Morphisms specified by a property of
the objects and underlying arrows give the initial category when the property
is closed under identities and composition. In the Hilbert space case the comparisons
are identities for the usual Hilbert tensor product. Without chosen object data,
a faithful forgetful functor can admit distinct monoidal structures.
-/
namespace OMA.S_mo_422166_c3
open CategoryTheory MonoidalCategory

universe v w u z

section Lift
variable {C : Type u} [Category.{v} C] [MonoidalCategory C]
  {D : Type z} [Category.{w} D] (F : D ⥤ C)

/-- The chosen product and unit upstairs, together with identifications downstairs. -/
structure ObjectLift where
  tensor : D → D → D
  unit : D
  μ : ∀ X Y, F.obj X ⊗ F.obj Y ≅ F.obj (tensor X Y)
  ε : 𝟙_ C ≅ F.obj unit

variable {F} (L : ObjectLift F)
namespace ObjectLift

def tensorImage {X X' Y Y' : D} (f : X ⟶ X') (g : Y ⟶ Y') :
    F.obj (L.tensor X Y) ⟶ F.obj (L.tensor X' Y') :=
  (L.μ X Y).inv ≫ (F.map f ⊗ₘ F.map g) ≫ (L.μ X' Y').hom

def assocImage (X Y Z : D) :
    F.obj (L.tensor (L.tensor X Y) Z) ≅ F.obj (L.tensor X (L.tensor Y Z)) :=
  ((L.μ (L.tensor X Y) Z).symm ≪≫ ((L.μ X Y).symm ⊗ᵢ Iso.refl _))
    ≪≫ α_ (F.obj X) (F.obj Y) (F.obj Z)
    ≪≫ ((Iso.refl _ ⊗ᵢ L.μ Y Z) ≪≫ L.μ X (L.tensor Y Z))

def leftImage (X : D) : F.obj (L.tensor L.unit X) ≅ F.obj X :=
  ((L.μ L.unit X).symm ≪≫ (L.ε.symm ⊗ᵢ Iso.refl _)) ≪≫ λ_ (F.obj X)

def rightImage (X : D) : F.obj (L.tensor X L.unit) ≅ F.obj X :=
  ((L.μ X L.unit).symm ≪≫ (Iso.refl _ ⊗ᵢ L.ε.symm)) ≪≫ ρ_ (F.obj X)

/-- Closure under the transported operations, including both directions of the constraints
through the requirement that the constraints lift to isomorphisms. -/
structure Closed : Prop where
  tensor : ∀ {X X' Y Y'} (f : X ⟶ X') (g : Y ⟶ Y'),
    ∃ h : L.tensor X Y ⟶ L.tensor X' Y', F.map h = L.tensorImage f g
  assoc : ∀ X Y Z, ∃ a : L.tensor (L.tensor X Y) Z ≅ L.tensor X (L.tensor Y Z),
    F.mapIso a = L.assocImage X Y Z
  left : ∀ X, ∃ a : L.tensor L.unit X ≅ X, F.mapIso a = L.leftImage X
  right : ∀ X, ∃ a : L.tensor X L.unit ≅ X, F.mapIso a = L.rightImage X

/-- The candidate uses exactly the chosen objects and the prescribed comparisons and
preserves the transported structural maps. Heterogeneous equality accounts for the
object equalities in the targets of the comparisons. -/
def CompatibleStruct (m : MonoidalCategoryStruct D) : Prop :=
  letI := m
  (fun X Y : D => X ⊗ Y) = L.tensor ∧
    (𝟙_ D) = L.unit ∧
    ∃ d : Monoidal.InducingFunctorData F, HEq d.μIso L.μ ∧ HEq d.εIso L.ε

def Compatible (m : MonoidalCategory D) : Prop :=
  L.CompatibleStruct m.toMonoidalCategoryStruct

end ObjectLift

def Strong (F : D ⥤ C) (m : MonoidalCategory D) : Prop :=
  letI := m
  Nonempty F.Monoidal

end Lift

section RawCategory

variable {C : Type u} [Category.{v} C] {D : Type z} (obj : D → C)

/-- The induced category retains the chosen objects and only the admissible arrows.
The morphism property can depend on the chosen objects, even over the same base object. -/
def rawForget (P : MorphismProperty (InducedCategory C obj)) [P.IsMultiplicative] :
    WideSubcategory P ⥤ C :=
  wideSubcategoryInclusion P ⋙ inducedFunctor obj

end RawCategory

section HilbertExample

def finiteComplex : ObjectProperty (ModuleCat.{0} ℂ) :=
  fun X => FiniteDimensional ℂ X

abbrev FinVect := finiteComplex.FullSubcategory

instance : finiteComplex.IsMonoidal where
  prop_unit := by
    change FiniteDimensional ℂ ℂ
    infer_instance
  prop_tensor X Y hX hY := by
    letI : FiniteDimensional ℂ X := hX
    letI : FiniteDimensional ℂ Y := hY
    change FiniteDimensional ℂ (TensorProduct ℂ X Y)
    infer_instance

/-- In finite dimension the normed inner product spaces are complete. -/
structure Hilbert where
  carrier : Type
  [normed : NormedAddCommGroup carrier]
  [innerProduct : InnerProductSpace ℂ carrier]
  [finite : FiniteDimensional ℂ carrier]

instance (X : Hilbert) : NormedAddCommGroup X.carrier := X.normed
instance (X : Hilbert) : InnerProductSpace ℂ X.carrier := X.innerProduct
instance (X : Hilbert) : FiniteDimensional ℂ X.carrier := X.finite

instance : Category Hilbert where
  Hom X Y := X.carrier ≃ₗᵢ[ℂ] Y.carrier
  id X := LinearIsometryEquiv.refl ℂ X.carrier
  comp f g := f.trans g
  id_comp _ := by ext; rfl
  comp_id _ := by ext; rfl
  assoc _ _ _ := by ext; rfl

def Hilbert.forget : Hilbert ⥤ FinVect where
  obj X := ⟨ModuleCat.of ℂ X.carrier, X.finite⟩
  map f := ObjectProperty.homMk (ModuleCat.ofHom f.toLinearEquiv.toLinearMap)

noncomputable def Hilbert.tensor (X Y : Hilbert) : Hilbert where
  carrier := TensorProduct ℂ X.carrier Y.carrier

noncomputable def Hilbert.unit : Hilbert where
  carrier := ℂ

noncomputable def hilbertLift : ObjectLift Hilbert.forget where
  tensor := Hilbert.tensor
  unit := Hilbert.unit
  μ _ _ := Iso.refl _
  ε := Iso.refl _

end HilbertExample

def constantObj (_ : Bool) : Discrete PUnit.{1} := ⟨PUnit.unit⟩
abbrev TwoObjects := InducedCategory (Discrete PUnit.{1}) constantObj
abbrev constantForget : TwoObjects ⥤ Discrete PUnit.{1} := inducedFunctor constantObj

theorem main :
    (∀ {C : Type u} [Category.{v} C] [MonoidalCategory C]
      {D : Type z} [Category.{w} D] (F : D ⥤ C) [F.Faithful] (L : ObjectLift F),
      L.Closed ↔ ∃! m : MonoidalCategory D, L.Compatible m ∧ Strong F m) ∧
    (∀ {C : Type u} [Category.{v} C] {D : Type z} (obj : D → C)
      (P : MorphismProperty (InducedCategory C obj)) [P.IsMultiplicative],
      (rawForget obj P).Faithful) ∧
    Hilbert.forget.Faithful ∧
    (∃! m : MonoidalCategory Hilbert, hilbertLift.Compatible m ∧ Strong Hilbert.forget m) ∧
    (∃ m n : MonoidalCategory TwoObjects,
      Strong constantForget m ∧ Strong constantForget n ∧
      m.toMonoidalCategoryStruct.tensorUnit ≠ n.toMonoidalCategoryStruct.tensorUnit) := by sorry

end OMA.S_mo_422166_c3
