-- corrects: mo-387310
import Mathlib

open MeasureTheory Filter Topology
namespace OMA.S_mo_387310_c2

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

variable {d : ℕ}

/-- The symmetrized principal value integrand of the positive fractional Laplacian.
Pair the displacements h and -h before integration to cancel the linear singularity. -/
noncomputable def pvKernel (s c : ℝ) (u : Space d → ℝ) (x h : Space d) : ℝ :=
  (2 * u x - u (x + h) - u (x - h)) * (c / (2 * ‖h‖ ^ ((d : ℝ) + 2*s)))

noncomputable def partialD (u : Space d → ℝ) (i : Fin d) (x : Space d) : ℝ :=
  fderiv ℝ u x (EuclideanSpace.single i 1)

noncomputable def energy (s c : ℝ) (v : Space d → ℝ) (x h : Space d) : ℝ :=
  ((v x - v (x + h))^2 + (v x - v (x - h))^2) * (c / (2 * ‖h‖ ^ ((d : ℝ) + 2*s)))

/-- Existence and value in the symmetric second-difference formulation. -/
def HasFracLap (s c : ℝ) (u : Space d → ℝ) (x : Space d) (a : ℝ) : Prop :=
  Integrable (pvKernel s c u x) ∧ (∫ h, pvKernel s c u x h) = a

/-- A mixed local/nonlocal Bochner formula for locally s-harmonic functions.
The left side is (-Δ)^s applied to the squared Euclidean gradient.
Its negative half is the sum of the fractional energies of the partials
(with the usual factor 1/2). The local majorants control only paired
second differences, which for smooth data are quadratic at the origin.
No harmonicity outside the neighborhood or of the partials is assumed. -/
theorem main : ∀ {d : ℕ}, 0 < d → ∀ s c : ℝ, 0 < s → s < 1 → 0 < c →
    ∀ (u : Space d → ℝ) (x : Space d), ContDiff ℝ 1 u →
    (∀ᶠ y in 𝓝 x, HasFracLap s c u y 0) →
    (∀ i : Fin d, ∃ B : Space d → ℝ, Integrable B ∧
      ∀ᶠ y in 𝓝 x, ∀ h, ‖pvKernel s c (partialD u i) y h‖ ≤ B h) →
    (∀ i : Fin d, Integrable (energy s c (partialD u i) x)) →
    HasFracLap s c (fun y => ∑ i, (partialD u i y)^2) x
      (-(∑ i, ∫ h, energy s c (partialD u i) x h)) := by sorry

end OMA.S_mo_387310_c2
