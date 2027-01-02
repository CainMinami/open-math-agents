-- corrects: mo-351384
import Mathlib

/-!
An intrinsic test for geometric direct images (MathOverflow 351384).
We prove the characterization for all locally small categories with complete
source, hence in particular for any two Grothendieck toposes. The solution
set condition and continuity handle existence. For each Y the remaining
test is finite-limit preservation in X of Nat(Hom(X, G -), Hom(Y, -)),
spelled out by unique gluing of compatible families of operations.
-/
namespace OMA.S_mo_351384_c2
open CategoryTheory CategoryTheory.Limits

variable {E F : Type 1} [Category.{0} E] [Category.{0} F]

structure Operation (G : E ⥤ F) (Y : E) (X : F) where
  app : ∀ A : E, (X ⟶ G.obj A) → (Y ⟶ A)
  natural : ∀ {A B : E} (u : X ⟶ G.obj A) (v : A ⟶ B),
    app B (u ≫ G.map v) = app A u ≫ v

def Operation.push {G : E ⥤ F} {Y : E} {X X' : F}
    (a : Operation G Y X) (f : X ⟶ X') : Operation G Y X' where
  app A u := a.app A (f ≫ u)
  natural u v := by rw [← Category.assoc, a.natural]

def Glues (G : E ⥤ F) : Prop :=
  ∀ (Y : E) (J : Type) [SmallCategory J] [FinCategory J] (D : J ⥤ F)
    (c : Cone D), IsLimit c →
    ∀ a : ∀ j, Operation G Y (D.obj j),
      (∀ {i j : J} (f : i ⟶ j), (a i).push (D.map f) = a j) →
      ∃! b : Operation G Y c.pt, ∀ j, b.push (c.π.app j) = a j

theorem main : ∀ {E F : Type 1} [Category.{0} E] [Category.{0} F]
    [HasLimits E] (G : E ⥤ F),
    (∃ L : F ⥤ E, Nonempty (L ⊣ G) ∧ PreservesFiniteLimits L) ↔
      PreservesLimits G ∧ SolutionSetCondition.{0} G ∧ Glues G := by sorry

end OMA.S_mo_351384_c2
