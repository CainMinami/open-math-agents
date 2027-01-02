-- corrects: mo-103200-c2
import Mathlib

/-!
Source: https://mathoverflow.net/questions/103200

Deligne's convention is the strictly commutative one in SGA 4, XVIII,
1.4.1–1.4.5. In the symmetric monoidal presentation with a specified unit,
the translation functors in that definition are equivalences exactly when
every object has a tensor inverse up to isomorphism. On any site, the
criterion applies in every fibre, with the same descent and restriction data.
The three extra conditions are independent, already on the terminal site.
The discrete natural-number fibre comes from mo-103200-c2. Here all three
examples satisfy the same pseudofunctor stack and restriction conditions as
in the general comparison, and each fails exactly one Picard condition.
-/

namespace OMA.S_mo_103200_c3

open CategoryTheory MonoidalCategory Bicategory

universe u v w z

def AllArrowsInvertible (C : Type u) [Category.{v} C] : Prop :=
  ∀ ⦃X Y : C⦄ (f : X ⟶ Y), IsIso f

def TensorInverses (C : Type u) [Category.{v} C] [MonoidalCategory C] : Prop :=
  ∀ X : C, ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C)

def DiagonalSymmetry (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] : Prop :=
  ∀ X : C, (β_ X X).hom = 𝟙 (X ⊗ X)

/-- The symmetric monoidal presentation of Deligne's fibre condition. -/
def DeligneFibre (C : Type u) [Category.{v} C] [MonoidalCategory C]
    [SymmetricCategory C] : Prop :=
  AllArrowsInvertible C ∧ (∀ X : C, (tensorLeft X).IsEquivalence) ∧ DiagonalSymmetry C

abbrev Fibre {B : Type u} [Category.{v} B]
    (F : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{z,w}) (U : Bᵒᵖ) : Type w :=
  F.obj (.mk U)

abbrev Restriction {B : Type u} [Category.{v} B]
    (F : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{z,w}) {U V : Bᵒᵖ} (f : U ⟶ V) :
    Fibre F U ⥤ Fibre F V :=
  (F.map ⟨f⟩).toFunctor

/-- The restriction functors are strong symmetric monoidal and the
pseudofunctor's identity and composition constraints are monoidal. -/
structure SymmetricRestrictions {B : Type u} [Category.{v} B]
    (F : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{z,w})
    [∀ U, MonoidalCategory (Fibre F U)] [∀ U, SymmetricCategory (Fibre F U)] where
  braided : ∀ {U V : Bᵒᵖ} (f : U ⟶ V), (Restriction F f).Braided
  mapIdMonoidal : ∀ (U : Bᵒᵖ),
    letI := braided (𝟙 U)
    NatTrans.IsMonoidal (show Restriction F (𝟙 U) ⟶ 𝟭 (Fibre F U) from
      (F.mapId (.mk U)).hom.toNatTrans)
  mapCompMonoidal : ∀ {U V W : Bᵒᵖ} (f : U ⟶ V) (g : V ⟶ W),
    letI := braided f
    letI := braided g
    letI := braided (f ≫ g)
    NatTrans.IsMonoidal (show Restriction F (f ≫ g) ⟶ Restriction F f ⋙ Restriction F g from
      (F.mapComp ⟨f⟩ ⟨g⟩).hom.toNatTrans)

def DeligneStack {B : Type u} [Category.{v} B] (J : GrothendieckTopology B)
    (F : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{z,w})
    [∀ U, MonoidalCategory (Fibre F U)] [∀ U, SymmetricCategory (Fibre F U)]
    (_ : SymmetricRestrictions F) : Prop :=
  F.IsStack J ∧ ∀ U, DeligneFibre (Fibre F U)

abbrev PointSite := Discrete Unit

abbrev pointTopology : GrothendieckTopology PointSite := ⊥

theorem main :
    (∀ {B : Type u} [Category.{v} B] (J : GrothendieckTopology B)
      (F : LocallyDiscrete Bᵒᵖ ⥤ᵖ Cat.{z,w})
      [∀ U, MonoidalCategory (Fibre F U)] [∀ U, SymmetricCategory (Fibre F U)]
      (h : SymmetricRestrictions F) [F.IsStack J],
      DeligneStack J F h ↔
        (∀ U, AllArrowsInvertible (Fibre F U)) ∧
        (∀ U, TensorInverses (Fibre F U)) ∧
        (∀ U, DiagonalSymmetry (Fibre F U))) ∧
    (∃ (F : LocallyDiscrete PointSiteᵒᵖ ⥤ᵖ Cat.{0,0})
      (_ : ∀ U, MonoidalCategory (Fibre F U)) (_ : ∀ U, SymmetricCategory (Fibre F U))
      (h : SymmetricRestrictions F),
      F.IsStack pointTopology ∧ ¬ DeligneStack pointTopology F h ∧
      (∀ U, ¬ AllArrowsInvertible (Fibre F U)) ∧
      (∀ U, TensorInverses (Fibre F U)) ∧
      (∀ U, DiagonalSymmetry (Fibre F U))) ∧
    (∃ (F : LocallyDiscrete PointSiteᵒᵖ ⥤ᵖ Cat.{0,0})
      (_ : ∀ U, MonoidalCategory (Fibre F U)) (_ : ∀ U, SymmetricCategory (Fibre F U))
      (h : SymmetricRestrictions F),
      F.IsStack pointTopology ∧ ¬ DeligneStack pointTopology F h ∧
      (∀ U, AllArrowsInvertible (Fibre F U)) ∧
      (∀ U, ¬ TensorInverses (Fibre F U)) ∧
      (∀ U, DiagonalSymmetry (Fibre F U))) ∧
    (∃ (F : LocallyDiscrete PointSiteᵒᵖ ⥤ᵖ Cat.{0,0})
      (_ : ∀ U, MonoidalCategory (Fibre F U)) (_ : ∀ U, SymmetricCategory (Fibre F U))
      (h : SymmetricRestrictions F),
      F.IsStack pointTopology ∧ ¬ DeligneStack pointTopology F h ∧
      (∀ U, AllArrowsInvertible (Fibre F U)) ∧
      (∀ U, TensorInverses (Fibre F U)) ∧
      (∀ U, ¬ DiagonalSymmetry (Fibre F U))) := by
  sorry

end OMA.S_mo_103200_c3
