-- corrects: mo-352920
import Mathlib

/-!
# Calibration of the flat slice among free-boundary graphs in arbitrary dimension

Source: https://mathoverflow.net/questions/352920
Credit: @Kay0k1, @yhay81

The parent formalization `mo-352920` restricted the calibration of the flat slice to
1-dimensional graphs `u : ℝ → ℝ` over the fixed unit interval `[0, 1]` in the flat strip
`[0, 1] × ℝ`.

This statement generalizes the calibration to arbitrary dimension `n : ℕ` and any nonempty
bounded convex open domain `Ω ⊆ ℝ^n` (modelling the cylinder `Ω × ℝ` with free boundary on
`∂Ω × ℝ`): for every `C^1` function `u : EuclideanSpace ℝ (Fin n) → ℝ`,
1. the `n`-dimensional graph area `∫ x in Ω, √(1 + ‖∇u(x)‖^2)` is at least `volume.real Ω`
   (the area of the flat horizontal slice `Ω × {c}`), and
2. equality holds if and only if `u` is constant on `Ω` (i.e., `u` is a flat horizontal slice
   meeting `∂Ω × ℝ` orthogonally).

Not covered: existence and regularity of area-minimizing free-boundary hypersurfaces in
general compact Riemannian manifolds with boundary.
-/

namespace OMA.S_mo_352920_c2

open MeasureTheory Set

/-- Calibration inequality and rigidity for `C^1` free-boundary graphs over any bounded
convex open domain `Ω ⊆ ℝ^n`. -/
theorem main :
    ∀ (n : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin n))),
      IsOpen Ω → Convex ℝ Ω → Bornology.IsBounded Ω →
      ∀ u : EuclideanSpace ℝ (Fin n) → ℝ, ContDiff ℝ 1 u →
        volume.real Ω ≤ ∫ x in Ω, Real.sqrt (1 + ‖fderiv ℝ u x‖ ^ 2) ∧
        ((∫ x in Ω, Real.sqrt (1 + ‖fderiv ℝ u x‖ ^ 2)) = volume.real Ω ↔
          ∀ x ∈ Ω, ∀ y ∈ Ω, u x = u y) := by
  sorry

end OMA.S_mo_352920_c2
