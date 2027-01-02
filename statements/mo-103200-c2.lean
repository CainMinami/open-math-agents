-- corrects: mo-103200
import Mathlib

/-!
On the terminal site a normalized indexed category is specified by its single
fiber C, with identity restriction (hence strictly symmetric monoidal).
All overlaps are the unique point. We spell out full faithfulness and
essential surjectivity of descent for every covering family, allowing
repetitions. A single such site suffices to separate the two notions.
-/
namespace OMA.S_mo_103200_c2
open CategoryTheory MonoidalCategory

abbrev PointSite := Discrete Unit

def IsStackAtPoint (C : Type) [Category.{0} C] : Prop :=
  ∀ (U : PointSite) (I : Type) (V : I → PointSite) (f : ∀ i, V i ⟶ U),
    Sieve.ofArrows V f ∈ (⊥ : GrothendieckTopology PointSite) U →
    (∀ (X Y : C) (g : I → (X ⟶ Y)), (∀ i j, g i = g j) →
      ∃! h : X ⟶ Y, ∀ i, h = g i) ∧
    (∀ (X : I → C) (e : ∀ i j, X i ≅ X j),
      (∀ i j k, e i j ≪≫ e j k = e i k) →
      ∃ (A : C) (a : ∀ i, A ≅ X i), ∀ i j, a i ≪≫ e i j = a j)

def IsDelignePicard (C : Type) [Category.{0} C] [MonoidalCategory C]
    [SymmetricCategory C] : Prop :=
  IsStackAtPoint C ∧ (∀ {X Y : C} (f : X ⟶ Y), IsIso f) ∧
  (∀ X : C, ∃ Y : C, Nonempty (X ⊗ Y ≅ 𝟙_ C)) ∧
  (∀ X : C, (β_ X X).hom = 𝟙 (X ⊗ X))

theorem main : ∃ (C : Type) (_ : Category.{0} C) (_ : MonoidalCategory C)
    (_ : SymmetricCategory C), IsStackAtPoint C ∧
    (∀ {X Y : C} (f : X ⟶ Y), IsIso f) ∧ ¬ IsDelignePicard C := by
  sorry

end OMA.S_mo_103200_c2
