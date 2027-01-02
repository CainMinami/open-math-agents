-- corrects: mo-154486
import Mathlib

/-!
Uniquely ergodic hyperbolic invariant set, https://mathoverflow.net/questions/154486
Credit: @pankajarm

Let `K` be a compact invariant set of a homeomorphism `f` carrying exactly one invariant Borel probability, and let
that measure have full support in `K`, as the asker requires in the comments. Then `K` is minimal (every forward
orbit is dense in `K`), and either `K` is one periodic orbit (or fixed point), or `K` is a perfect set without
periodic points. The parent statement dropped the full support condition and only gave a homoclinic counterexample.
This is a partial answer to the classification: it holds for every homeomorphism, so in particular for a uniformly
hyperbolic `K`, but hyperbolicity is not used, and the finer structure of the perfect case (total disconnectedness,
Denjoy type, decay of gaps) is not treated. The invariant measure on an orbit closure is the Krylov-Bogolyubov one.
-/

namespace OMA.S_mo_154486_c2

open MeasureTheory

/-- `μ` is an `f`-invariant Borel probability measure carried by `K`. -/
def InvariantOn {X : Type} [MeasurableSpace X] (f : X → X) (K : Set X) (μ : Measure X) : Prop :=
  IsProbabilityMeasure μ ∧ MeasurePreserving f μ μ ∧ μ Kᶜ = 0

theorem main : ∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] (f : X ≃ₜ X) (K : Set X),
    IsCompact K → f '' K = K → ∀ μ : Measure X, InvariantOn f K μ →
    (∀ ν : Measure X, InvariantOn f K ν → ν = μ) →
    (∀ U : Set X, IsOpen U → (U ∩ K).Nonempty → 0 < μ U) →
    (∀ x ∈ K, closure (Set.range fun n : ℕ => f^[n] x) = K) ∧
    ((∃ x ∈ K, ∃ n : ℕ, 0 < n ∧ f^[n] x = x ∧ K = {y | ∃ k < n, f^[k] x = y}) ∨
      (Perfect K ∧ ∀ x ∈ K, x ∉ Function.periodicPts f)) := by sorry

end OMA.S_mo_154486_c2
