-- corrects: mo-203155
import Mathlib

namespace OMA.S_mo_203155_c2

/-- MO 203155. An exact criterion in terms of the original odd and even maps.
The even maps factor through the preceding inverses with factors in one
compact subset of the continuous self-maps (uniform convergence topology).
The compact set may include limits that are no longer homeomorphisms. -/
theorem main :
    ∀ (X : Type) [MetricSpace X] [CompactSpace X] (f : ℕ → X ≃ₜ X),
      UniformEquicontinuous (fun (n : ℕ) (x : X) => f (2*n + 2) (f (2*n + 1) x)) ↔
      ∃ K : Set C(X, X), IsCompact K ∧
        ∀ n : ℕ, ∃ g ∈ K, ∀ y : X, f (2*n + 2) y = g ((f (2*n + 1)).symm y) := by sorry

end OMA.S_mo_203155_c2
