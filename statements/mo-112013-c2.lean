-- corrects: mo-112013
import Mathlib

/-!
Kevin Walker, Morita semi-equivalences, MathOverflow 112013.

Use the bicategory of algebras in R-modules. Its arrows A ⟶ B are
(A,B)-bimodules, composition is the coequalizer defining balanced tensor
product, and identities are regular bimodules. Taking D to be the unit
algebra gives ordinary left modules. We allow a commuting D-action too.

P = M ⊗[B] N is an associative, possibly nonunital, idempotent algebra
in A-bimodules. The excluded modules are precisely those admitting no
invertible associative P-action. There is also a test using maps of right
modules. Any map inverted by tensoring with P must be inverted by every
induced module. For a comparison between P and A inverted by P, that
single test is exact, in either direction (cf. Theo Johnson-Freyd's answer).
No comparison, adjunction, or involution is required for the general result.
-/
namespace OMA.S_mo_112013_c2
open CategoryTheory Bicategory

variable {C : Type 1} [Bicategory.{0, 1} C] {A B D : C}

def Induced (M : A ⟶ B) (X : A ⟶ D) : Prop :=
  ∃ Y : B ⟶ D, Nonempty (M ≫ Y ≅ X)

def Firm (P : A ⟶ A) (mul : P ≫ P ≅ P) (X : A ⟶ D) : Prop :=
  ∃ a : P ≫ X ≅ X,
    mul.hom ▷ X ≫ a.hom = (α_ P P X).hom ≫ P ◁ a.hom ≫ a.hom

def Classification (M : A ⟶ B) (N : B ⟶ A) (D : C) : Prop :=
  let P := M ≫ N
  (∀ Y Z : B ⟶ D, Nonempty (M ≫ Y ≅ M ≫ Z) → Nonempty (Y ≅ Z)) ∧
  (∃ mul : P ≫ P ≅ P,
    mul.hom ▷ P ≫ mul.hom = (α_ P P P).hom ≫ P ◁ mul.hom ≫ mul.hom ∧
    ∀ X : A ⟶ D, (¬ Induced M X) ↔ ¬ Firm P mul X) ∧
  (∀ X : A ⟶ D, Induced M X → ∀ (E : C) (U V : E ⟶ A) (f : U ⟶ V),
    IsIso (f ▷ P) → IsIso (f ▷ X)) ∧
  (∀ q : P ⟶ 𝟙 A, IsIso (q ▷ P) → ∀ X : A ⟶ D,
    Induced M X ↔ IsIso (q ▷ X)) ∧
  (∀ q : 𝟙 A ⟶ P, IsIso (q ▷ P) → ∀ X : A ⟶ D,
    Induced M X ↔ IsIso (q ▷ X))


theorem main :
    ∀ (R : Type) [CommRing R] (A B D : Mon (ModuleCat.{0} R))
      (M : Bimod A B) (N : Bimod B A), Nonempty (N.tensorBimod M ≅ Bimod.regular B) →
      @Classification (Mon (ModuleCat.{0} R)) Bimod.monBicategory A B M N D := by sorry

end OMA.S_mo_112013_c2
