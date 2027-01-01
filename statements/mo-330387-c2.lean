-- corrects: mo-330387
import Mathlib

namespace OMA.S_mo_330387_c2

open MeasureTheory Filter Set
open scoped Topology ContDiff Manifold Laplacian
noncomputable section

/-!
A counterexample to the general sufficiency question in MO 330387.
We work on the compact Euclidean manifold of dimension zero with its
Riemannian volume (unit mass at its unique point). The heat operator
uses the Euclidean Laplacian. All integrals are Lebesgue integrals.
The obstruction is failure of integrability of the differentiated
convolution, even with a differentiable left side. This does not concern
the more specific Gaussian ansatz or improper integral interpretations.
-/

abbrev M := EuclideanSpace ℝ (Fin 0)
abbrev Kernel := ℝ → M → M → ℝ
def vol : Measure M := Measure.dirac 0

def regular (K : Kernel) : Prop :=
  ContDiffOn ℝ ∞ (fun p : ℝ × M × M => K p.1 p.2.1 p.2.2) {p | 0 < p.1} ∧
  Integrable (fun p : ℝ × M × M => K p.1 p.2.1 p.2.2)
    ((volume.restrict (Ici 0)).prod (vol.prod vol))

def initialDelta (A : Kernel) : Prop :=
  ∀ (x : M) (φ : M → ℝ), Continuous φ →
    Tendsto (fun t => ∫ z, A t x z * φ z ∂vol) (𝓝[>] 0) (𝓝 (φ x))

def heat (K : Kernel) : Kernel := fun t x y =>
  deriv (fun u => K u x y) t - (Δ (fun w => K t w y)) x

def integrand (A B : Kernel) (t : ℝ) (x y : M) (s : ℝ) : ℝ :=
  ∫ z, A (t - s) x z * B s z y ∂vol

def conv (A B : Kernel) : Kernel := fun t x y =>
  ∫ s in (0 : ℝ)..t, integrand A B t x y s

theorem main :
    CompactSpace M ∧ IsManifold 𝓘(ℝ, M) ∞ M ∧
    ∃ A B : Kernel, regular A ∧ regular B ∧ initialDelta A ∧
      (∀ t : ℝ, 0 < t → ∀ x y, IntervalIntegrable (integrand A B t x y) volume 0 t) ∧
      ∃ (t : ℝ) (x y : M), 0 < t ∧
        DifferentiableAt ℝ (fun u => conv A B u x y) t ∧
        ¬ IntervalIntegrable (integrand (heat A) B t x y) volume 0 t ∧
        heat (conv A B) t x y ≠ B t x y + conv (heat A) B t x y := by
  sorry

end
end OMA.S_mo_330387_c2
