-- corrects: mo-270268
import Mathlib

/-!
Ergodicity and dense orbits, https://mathoverflow.net/questions/270268
Credit: @pankajarm

Here `T` is continuous, measure preserving and ergodic for a finite Borel measure `μ` of full support (no
compactness, separation or regularity is needed for what is proved). (1) For every sequence of nonempty
open sets `U k`, almost every point visits every `U k` infinitely often (Poincaré recurrence plus
ergodicity). (2) If `X` is second countable and nonempty, almost every orbit is dense, so a dense orbit exists.
This is a background result: (2) contains the metrizable case, which the question recalls as well known, and (1)
is the countable-family fact behind it, valid in every such space; whether a dense orbit must exist for separable but not second countable `X` is not
covered.
-/

namespace OMA.S_mo_270268_c2

open MeasureTheory Filter

theorem main :
    ∀ (X : Type) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
      (μ : Measure X) [IsFiniteMeasure μ] (T : X → X),
      (∀ U : Set X, IsOpen U → U.Nonempty → 0 < μ U) → Continuous T → Ergodic T μ →
      (∀ U : ℕ → Set X, (∀ k, IsOpen (U k) ∧ (U k).Nonempty) →
        ∀ᵐ x ∂μ, ∀ k, ∃ᶠ n in atTop, T^[n] x ∈ U k) ∧
      ([SecondCountableTopology X] → [Nonempty X] →
        (∀ᵐ x ∂μ, Dense (Set.range fun n : ℕ => T^[n] x)) ∧
          ∃ x : X, Dense (Set.range fun n : ℕ => T^[n] x)) := by sorry

end OMA.S_mo_270268_c2
