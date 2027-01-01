-- corrects: mo-492323
import Mathlib

/-!
MathOverflow 492323, "Is there a model category structure for C-homotopy?"
https://mathoverflow.net/questions/492323

We address the first category in the question, the full category of topological
spaces. All spaces, including the connected parameter, are small. The model
structure is unrestricted except for its specified class of weak equivalences.
-/

namespace OMA.S_mo_492323_c2

open CategoryTheory HomotopicalAlgebra

/-- Homotopy through a family parametrized by any connected space. -/
def CHomotopic {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f g : C(X, Y)) : Prop :=
  ∃ (Z : Type) (_ : TopologicalSpace Z), ConnectedSpace Z ∧
    ∃ (z₀ z₁ : Z) (h : C(Z × X, Y)), (∀ x, h (z₀, x) = f x) ∧ (∀ x, h (z₁, x) = g x)

/-- A continuous map admitting a two-sided inverse up to C-homotopy. -/
def CHomotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) : Prop :=
  ∃ g : C(Y, X), CHomotopic (f.comp g) (ContinuousMap.id Y) ∧
    CHomotopic (g.comp f) (ContinuousMap.id X)

/-- Does Top admit a model structure with precisely the C-homotopy equivalences
as weak equivalences? -/
theorem main :
    ∃ M : ModelCategory TopCat.{0},
      letI : ModelCategory TopCat.{0} := M
      ∀ {X Y : TopCat.{0}} (f : X ⟶ Y), WeakEquivalence f ↔ CHomotopyEquiv f.hom := by
  sorry

end OMA.S_mo_492323_c2
