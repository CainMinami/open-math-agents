-- corrects: mo-412187
import Mathlib

/-!
https://mathoverflow.net/questions/412187

One answer to the slice formulation is a tensor on the category of arrows
with fixed base. Forget the structure map after tensoring. For arrows into
the base and arrows out of it respectively, the following exhibits coherent
monoidal structures recovering the two universal squares, naturally in both
arguments. No uniqueness of a generalization is intended.
-/

namespace OMA.S_mo_412187_c2

open CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory

theorem main : ∀ (C : Type 1) [Category.{0} C] (X : C),
    (HasPullbacks C →
      ∃ M : MonoidalCategory (Over X),
        letI := M
        ∃ (p : ∀ A B : Over X, A ⊗ B ⟶ A) (q : ∀ A B : Over X, A ⊗ B ⟶ B),
          (∀ A B, IsPullback (p A B).left (q A B).left A.hom B.hom) ∧
          (∀ {A B A' B'} (f : A ⟶ A') (g : B ⟶ B'),
            (f ⊗ₘ g) ≫ p A' B' = p A B ≫ f ∧
            (f ⊗ₘ g) ≫ q A' B' = q A B ≫ g)) ∧
    (HasPushouts C →
      ∃ M : MonoidalCategory (Under X),
        letI := M
        ∃ (i : ∀ A B : Under X, A ⟶ A ⊗ B) (j : ∀ A B : Under X, B ⟶ A ⊗ B),
          (∀ A B, IsPushout A.hom B.hom (i A B).right (j A B).right) ∧
          (∀ {A B A' B'} (f : A ⟶ A') (g : B ⟶ B'),
            i A B ≫ (f ⊗ₘ g) = f ≫ i A' B' ∧
            j A B ≫ (f ⊗ₘ g) = g ≫ j A' B')) := by sorry

end OMA.S_mo_412187_c2
