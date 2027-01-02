-- corrects: mo-235381
import Mathlib

/-! Source: https://mathoverflow.net/questions/235381

A sufficient condition in the variational formulation is continuity of bounded
continuous potentials in the uniform norm. The form core is common to all
potentials, and its normalized part is nonempty in every dimension.
-/

namespace OMA.S_mo_235381_c2

open MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff

/-- Real compactly supported smooth functions of unit L² norm. -/
def tests (n : ℕ) : Set (EuclideanSpace ℝ (Fin n) → ℝ) :=
  {u | ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧ (∫ x, u x ^ 2) = 1}

/-- Rayleigh infimum for the Schrödinger form on the normalized test functions. -/
noncomputable def ground (n : ℕ) (V : EuclideanSpace ℝ (Fin n) →ᵇ ℝ) : ℝ :=
  sInf ((fun u : EuclideanSpace ℝ (Fin n) → ℝ =>
    (∫ x, ‖fderiv ℝ u x‖ ^ 2) + ∫ x, V x * u x ^ 2) '' tests n)

theorem main : ∀ n : ℕ, (tests n).Nonempty ∧
    ∀ V W : EuclideanSpace ℝ (Fin n) →ᵇ ℝ, |ground n V - ground n W| ≤ ‖V - W‖ := by sorry

end OMA.S_mo_235381_c2
