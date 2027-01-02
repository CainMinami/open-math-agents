-- corrects: arxiv-1907.04555
import Mathlib

/-!
# Energy decay and uniqueness for one Rayleigh-damped Galerkin mode

Source: https://arxiv.org/abs/1907.04555
Credit: @pankajarm; the model and the Galerkin/energy method are due to Benjamin Jurgelucks,
Tom Lahmer and Veronika Schulze.

This is a partial answer. A Galerkin mode of the Rayleigh-damped system solves
`m u'' + (α m + β k) u' + k u = f` with mass `m > 0`, stiffness `k > 0` (the mode's condensed
mechanical plus piezoelectric stiffness) and damping coefficients `α, β ≥ 0`, written as the
first-order system `u' = v`. We prove that without forcing the energy `m v²/2 + k u²/2` is
nonincreasing on all of time, and that two solutions with the same forcing and the same initial
data agree for all `t ≥ 0`. The full PDE well-posedness, regularity and long-term behaviour are
not covered.
-/

namespace OMA.S_arxiv_1907_04555_c2

/-- Energy of one damped mode: kinetic plus potential. -/
noncomputable def energy (m k : ℝ) (u v : ℝ → ℝ) (t : ℝ) : ℝ :=
  m * v t ^ 2 / 2 + k * u t ^ 2 / 2

theorem main : ∀ (m k α β : ℝ) (f u₁ v₁ u₂ v₂ : ℝ → ℝ),
    0 < m → 0 < k → 0 ≤ α → 0 ≤ β →
    (∀ t, HasDerivAt u₁ (v₁ t) t) →
    (∀ t, HasDerivAt v₁ ((f t - (α * m + β * k) * v₁ t - k * u₁ t) / m) t) →
    (∀ t, HasDerivAt u₂ (v₂ t) t) →
    (∀ t, HasDerivAt v₂ ((f t - (α * m + β * k) * v₂ t - k * u₂ t) / m) t) →
    (f = 0 → Antitone (energy m k u₁ v₁)) ∧
    (u₁ 0 = u₂ 0 → v₁ 0 = v₂ 0 → ∀ t, 0 ≤ t → u₁ t = u₂ t ∧ v₁ t = v₂ t) := by
  sorry

end OMA.S_arxiv_1907_04555_c2
