-- corrects: mo-117103
import Mathlib

/-!
Is the product of a discretely Lindelöf space with [0,1] discretely Lindelöf?, https://mathoverflow.net/questions/117103
Credit: @pankajarm
This is a partial answer: a reduction, not a decision. The asker remarks that it would be enough to know that the closure
of a countable union of discrete subspaces is Lindelöf. `main` proves that, for each single space X, this condition is
exactly what is needed: it is equivalent to X × [0,1] being discretely Lindelöf, to X × (ω+1) being discretely Lindelöf,
and to X × K being discretely Lindelöf for every second countable compact space K. In particular the [0,1] and the ω+1
version of the question have the same answer for every X. No separation axiom is assumed. Whether every discretely Lindelöf
X satisfies the condition is not covered.
-/

namespace OMA.S_mo_117103_c2

/-- The closure of every discrete subset is Lindelöf. -/
def DiscretelyLindelof (X : Type) [TopologicalSpace X] : Prop :=
  ∀ D : Set X, DiscreteTopology D → IsLindelof (closure D)

/-- The closure of every countable union of discrete subsets is Lindelöf. -/
def SigmaDiscretelyLindelof (X : Type) [TopologicalSpace X] : Prop :=
  ∀ D : ℕ → Set X, (∀ n, DiscreteTopology (D n)) → IsLindelof (closure (⋃ n, D n))

/-- `OnePoint ℕ`, the one-point compactification of the discrete space ℕ, is the space ω + 1. -/
theorem main :
    ∀ (X : Type) [TopologicalSpace X],
      (SigmaDiscretelyLindelof X ↔ DiscretelyLindelof (X × unitInterval)) ∧
      (SigmaDiscretelyLindelof X ↔ DiscretelyLindelof (X × OnePoint ℕ)) ∧
      (SigmaDiscretelyLindelof X ↔
        ∀ (K : Type) [TopologicalSpace K] [CompactSpace K] [SecondCountableTopology K],
          DiscretelyLindelof (X × K)) := by sorry

end OMA.S_mo_117103_c2
