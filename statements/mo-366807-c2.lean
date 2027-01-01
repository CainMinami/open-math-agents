-- corrects: mo-366807
import Mathlib

open Filter Set
open scoped Manifold Topology

namespace OMA.S_mo_366807_c2

/-!
For a compact connected Riemann surface the geometric genus is the complex
dimension of the space of holomorphic one-forms. We express the existence
of two independent forms by their local primitives, paired into one map.
Primitives on overlapping neighborhoods differ by locally constant vectors.
Independence says that no nonzero linear combination has locally constant
primitives everywhere. This uses only the local description of differentials
on a curve and makes no uniformization assumption.
-/

def GenusAtLeastTwo (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] : Prop :=
  ∃ (U : X → Set X) (P : X → X → ℂ × ℂ),
    (∀ x, IsOpen (U x) ∧ x ∈ U x) ∧
    (∀ x, MDifferentiableOn 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ × ℂ) (P x) (U x)) ∧
    (∀ x y z, z ∈ U x → z ∈ U y →
      ∀ᶠ w in 𝓝 z, P x w - P y w = P x z - P y z) ∧
    (∀ L : (ℂ × ℂ) →L[ℂ] ℂ, L ≠ 0 →
      ∃ x, ¬ ∀ᶠ y in 𝓝 x, L (P x y) = L (P x x))

/-- The complex-geometric question of MathOverflow 366807, for the compact
Riemann surfaces underlying smooth projective complex curves of genus ≥ 2. -/
theorem main : ∀ (X : Type) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ConnectedSpace X] [SecondCountableTopology X] [ChartedSpace ℂ X]
    [IsManifold 𝓘(ℂ, ℂ) ⊤ X], GenusAtLeastTwo X →
    Finite {f : ℂ → X // MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) f ∧
      ∃ z w : ℂ, f z ≠ f w} := by sorry

end OMA.S_mo_366807_c2
