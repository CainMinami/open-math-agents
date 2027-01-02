-- corrects: mo-413591
import Mathlib

/-!
For f : X → point, use the étalé-space model of sheaves of sets.
An object is a local homeomorphism p : E → X. A map over X to the
pullback X × A of a set A is exactly a locally constant function E → A
(the first coordinate is forced to be p). Thus the universal arrows
below express existence of f♯, without choosing its action on morphisms.
The unit identifies exactly the points in the same connected component.
https://mathoverflow.net/questions/413591
-/
namespace OMA.S_mo_413591_c2

def Universal {E : Type} [TopologicalSpace E] {S : Type} (q : E → S) : Prop :=
  IsLocallyConstant q ∧ ∀ (A : Type) (g : E → A), IsLocallyConstant g →
    ∃! u : S → A, u ∘ q = g

def HasSharp (X : Type) [TopologicalSpace X] : Prop :=
  ∀ (E : Type) [TopologicalSpace E] (p : E → X), IsLocalHomeomorph p →
    ∃ (S : Type) (q : E → S), Universal q

theorem main : ∀ (X : Type) [TopologicalSpace X],
    (HasSharp X ↔ LocallyConnectedSpace X) ∧
    ∀ (E : Type) [TopologicalSpace E] (p : E → X), IsLocalHomeomorph p →
      ∀ (S : Type) (q : E → S), Universal q →
        Function.Surjective q ∧ ∀ x : E, {y | q y = q x} = connectedComponent x := by sorry

end OMA.S_mo_413591_c2
