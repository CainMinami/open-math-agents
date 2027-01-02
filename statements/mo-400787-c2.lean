-- corrects: mo-400787
import Mathlib

/-!
Density of invariant measure of stochastic differential equation,
https://mathoverflow.net/questions/400787
Credit: @pankajarm
Partial answer: yes in dimension one when σ has no zeros (no growth, global Lipschitz or uniform
ellipticity condition). Let b, σ : ℝ → ℝ be C^∞ with σ ≠ 0 everywhere, and let π be a probability
measure with ∫ (b φ' + σ²/2 φ'') dπ = 0 for all φ ∈ C_c^∞(ℝ). Then π has a density p which is C^∞
and strictly positive.
That an invariant measure of the SDE satisfies the displayed identity (Itô's formula) is used as
the definition of "stationary", not proved. Dimension d ≥ 2 and degenerate σ (Hörmander's
condition) are not covered.
-/

namespace OMA.S_mo_400787_c2

open MeasureTheory
open scoped ContDiff

/-- `π` is infinitesimally invariant for `dX = b(X) dt + σ(X) dW`: the generator
`b φ' + σ²/2 φ''` integrates to zero for every smooth compactly supported `φ`. -/
def IsStationary (b σ : ℝ → ℝ) (π : Measure ℝ) : Prop :=
  ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
    ∫ x, (b x * deriv φ x + σ x ^ 2 / 2 * deriv (deriv φ) x) ∂π = 0

theorem main :
    ∀ b σ : ℝ → ℝ, ContDiff ℝ ∞ b → ContDiff ℝ ∞ σ → (∀ x, σ x ≠ 0) →
      ∀ π : Measure ℝ, IsProbabilityMeasure π → IsStationary b σ π →
        ∃ p : ℝ → ℝ, ContDiff ℝ ∞ p ∧ (∀ x, 0 < p x) ∧
          π = volume.withDensity (fun x => ENNReal.ofReal (p x)) := by sorry

end OMA.S_mo_400787_c2
