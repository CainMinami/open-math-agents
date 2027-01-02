-- corrects: mo-314630
import Mathlib

/-!
Is there a rigid analytic geometry proof of the functional equation for the Riemann zeta function?,
https://mathoverflow.net/questions/314630
Credit: @pankajarm
Background result on the first item of the list, Haar measure on a Banach algebra, following Robert
Furber's comment. Over any complete, locally compact, nontrivially normed field (ℝ, ℂ, ℚ_p, ...), a
normed space is locally compact iff it is finite-dimensional (Riesz), and in that case it carries an
additive Haar measure. Also stated: the functional equation Λ(1 - s) = Λ(s) of the completed zeta function.
This is background, not an answer: Fremlin's result that a Haar measure forces local compactness, and
any rigid-analytic interpretation of Tate's thesis, are not covered.
-/

namespace OMA.S_mo_314630_c2

open MeasureTheory

theorem main :
    (∀ (𝕜 : Type) [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [LocallyCompactSpace 𝕜]
      (E : Type) [NormedAddCommGroup E] [NormedSpace 𝕜 E],
      (LocallyCompactSpace E ↔ FiniteDimensional 𝕜 E) ∧
      (∀ [MeasurableSpace E] [BorelSpace E], FiniteDimensional 𝕜 E →
        ∃ μ : Measure E, μ.IsAddHaarMeasure)) ∧
    (∀ p : ℕ, [Fact p.Prime] → LocallyCompactSpace ℚ_[p]) ∧
    (∀ s : ℂ, completedRiemannZeta (1 - s) = completedRiemannZeta s) := by
  sorry

end OMA.S_mo_314630_c2
