-- corrects: mo-442191
import Mathlib

namespace OMA.S_mo_442191_c2

open Set

/-- Conditions 2–4 of MathOverflow Question I. -/
def Operations (X : Type) (t : TopologicalSpace (Set X)) : Prop :=
  letI : TopologicalSpace (Set X) := t
  Continuous (fun ab : Set X × Set X => ab.1 ∪ ab.2) ∧
  Continuous (fun ab : Set X × Set X => ab.1 ∩ ab.2) ∧
  Continuous (fun ab : Set X × Set X => ab.1 \ ab.2)

def Singletons (X : Type) [TopologicalSpace X] (t : TopologicalSpace (Set X)) : Prop :=
  letI : TopologicalSpace (Set X) := t
  Continuous (fun x : X => ({x} : Set X))

/-- Each singleton can be distinguished from the empty set by an open set. -/
def Visible (X : Type) (t : TopologicalSpace (Set X)) : Prop :=
  letI : TopologicalSpace (Set X) := t
  ∀ x : X, ¬ Inseparable ({x} : Set X) ∅

/-!
MathOverflow 442191, Question I. We make “interesting” precise using T₀.
For 2–4 we obtain even a compact Hausdorff topology. For 1–4 the
obstruction persists if we only ask to distinguish singletons from ∅.
No separation or cardinality assumption is made on the original space.
-/
theorem main : ∀ (X : Type) [TopologicalSpace X],
    (∃ t : TopologicalSpace (Set X), Operations X t ∧
      @CompactSpace (Set X) t ∧ @T2Space (Set X) t) ∧
    ((∃ t : TopologicalSpace (Set X), Operations X t ∧ Singletons X t ∧
      @T0Space (Set X) t) ↔ DiscreteTopology X) ∧
    ((∃ t : TopologicalSpace (Set X), Operations X t ∧ Singletons X t ∧
      Visible X t) ↔ DiscreteTopology X) := by sorry

end OMA.S_mo_442191_c2
