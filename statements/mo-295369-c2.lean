-- corrects: mo-295369
import Mathlib

namespace OMA.S_mo_295369_c2

open scoped ContinuousMap
open Set

variable {X : Type} [TopologicalSpace X]

def Separates (A : Set X) (p : Set X × Set X) : Prop :=
  p.1 ⊆ A ∧ p.2 ⊆ Aᶜ

def Admissible (p : Set X × Set X) : Prop :=
  IsCompact p.1 ∧ IsCompact p.2 ∧ ∃ A, IsClopen A ∧ Separates A p

/-- Each family must have a member jointly separable with any prescribed
admissible pair. The selection must work simultaneously for all families
and the prescribed pair, using just one clopen subset of X. -/
def SimultaneousSeparation (X : Type) [TopologicalSpace X] : Prop :=
  ∀ F : ℕ → Set (Set X × Set X),
    (∀ n, ∀ p ∈ F n, Admissible p) →
    (∀ n, ∀ q, Admissible q →
      ∃ p ∈ F n, ∃ A, IsClopen A ∧ Separates A q ∧ Separates A p) →
    ∀ q, Admissible q →
      ∃ A, IsClopen A ∧ Separates A q ∧ ∀ n, ∃ p ∈ F n, Separates A p

theorem main : ∀ (X : Type) [TopologicalSpace X],
    BaireSpace C(X, Bool) ↔ SimultaneousSeparation X := by sorry

end OMA.S_mo_295369_c2
