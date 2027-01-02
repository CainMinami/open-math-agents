-- corrects: mo-356675
import Mathlib

/-!
Taras Banakh, MathOverflow 356675 (CC BY-SA 4.0).
The network refines every open neighbourhood at its point. Its members
need not be open. In Lean's order, t ≤ τ means that τ is coarser.
-/

namespace OMA.S_mo_356675_c2

def HasCountableNetwork (X : Type) [TopologicalSpace X] : Prop :=
  ∃ N : Set (Set X), N.Countable ∧
    ∀ U : Set X, IsOpen U → ∀ x ∈ U, ∃ s ∈ N, x ∈ s ∧ s ⊆ U

def ZeroDimensional (X : Type) [TopologicalSpace X] : Prop :=
  TopologicalSpace.IsTopologicalBasis {s : Set X | IsClopen s}

def Cometrizable (X : Type) [t : TopologicalSpace X] : Prop :=
  ∃ τ : TopologicalSpace X, t ≤ τ ∧ @TopologicalSpace.MetrizableSpace X τ ∧
    ∀ x : X, ∀ U ∈ @nhds X t x, ∃ V ∈ @nhds X t x, V ⊆ U ∧ @closure X τ V ⊆ U

def ZeroCometrizable (X : Type) [t : TopologicalSpace X] : Prop :=
  ∃ τ : TopologicalSpace X, t ≤ τ ∧ @TopologicalSpace.MetrizableSpace X τ ∧
    ∃ B : Set (Set X), @TopologicalSpace.IsTopologicalBasis X t B ∧
      ∀ s ∈ B, @IsOpen X t s ∧ @IsClosed X τ s

theorem main :
    ∀ (X : Type) [TopologicalSpace X],
      HasCountableNetwork X → ZeroDimensional X → Cometrizable X → ZeroCometrizable X := by
  sorry

end OMA.S_mo_356675_c2
