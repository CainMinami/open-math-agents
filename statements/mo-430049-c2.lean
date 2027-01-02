-- corrects: mo-430049
import Mathlib

/-!
Johnstone C2.1.7(ii), https://mathoverflow.net/questions/430049
复合筛由交给出。区分原覆盖族与其饱和化，后者足以应用层条件。
-/
namespace OMA.S_mo_430049_c2
open CategoryTheory

def Sifted {C : Type} [Category.{0} C] (T : Coverage C) : Prop :=
  ∀ {X : C} (D : Presieve X), D ∈ T X → ∃ R : Sieve X, D = R.arrows

def LocalCover {C : Type} [Category.{0} C] (T : Coverage C) {X : C}
    (R S : Sieve X) : Prop :=
  R.arrows ∈ T X ∧ ∀ {Y : C} (f : Y ⟶ X), R f → (S.pullback f).arrows ∈ T Y

theorem main :
    (∀ {C : Type} [Category.{0} C] (T : Coverage C), Sifted T →
      ∀ (A : Cᵒᵖ ⥤ Type), (∀ {Y : C} (D : Presieve Y), D ∈ T Y → Presieve.IsSheafFor A D) →
      ∀ {X : C} (R S : Sieve X), LocalCover T R S →
        (∀ {Y : C} (h : Y ⟶ X), (R ⊓ S) h ↔
          ∃ (Z : C) (f : Z ⟶ X) (g : Y ⟶ Z), R f ∧ (S.pullback f) g ∧ g ≫ f = h) ∧
        R ⊓ S ∈ T.toGrothendieck X ∧ Presieve.IsSheafFor A S.arrows) ∧
    (∃ (C : Type) (_ : Category.{0} C) (T : Coverage C), Sifted T ∧
      ∃ (A : Cᵒᵖ ⥤ Type), (∀ {Y : C} (D : Presieve Y), D ∈ T Y → Presieve.IsSheafFor A D) ∧
      ∃ (X : C) (R S : Sieve X), LocalCover T R S ∧ (R ⊓ S).arrows ∉ T X) := by sorry

end OMA.S_mo_430049_c2
