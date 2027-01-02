-- corrects: mo-348289
import Mathlib

/-!
A characterization of the round circle by chord lengths, https://mathoverflow.net/questions/348289
Credit: @pankajarm
Partial answer: the case `k = 1` of the question, with a fact about curves in higher dimension. A closed curve of length `L > 0` is an
`L`-periodic map `γ` on `ℝ` parametrised by arc length, so `d(s,t)` is the distance of `s - t` to `Lℤ`. First: a `C¹` closed
unit-speed curve in the plane satisfies `|γ s - γ t| = |γ s' - γ t'| ↔ d(s,t) = d(s',t')` if and only if it is a round circle of
radius `r` with `L = 2πr`. Second: in `ℝⁿ`, a continuous `L`-periodic curve whose chord length depends only on `d(s,t)` lies on a round
sphere (as the curve in `ℝ⁴` from a comment does, which is not a circle). The question for `k ≥ 2` is left open here.
-/

namespace OMA.S_mo_348289_c2

/-- Distance from `s` to `t` along a closed curve of length `L` parametrised by arc length:
the distance from `s - t` to the nearest multiple of `L`. -/
noncomputable def arcDist (L s t : ℝ) : ℝ := ‖((s - t : ℝ) : AddCircle L)‖

theorem main :
    (∀ (L : ℝ) (γ : ℝ → ℂ), 0 < L → Function.Periodic γ L → ContDiff ℝ 1 γ → (∀ t, ‖deriv γ t‖ = 1) →
      ((∀ s t s' t', dist (γ s) (γ t) = dist (γ s') (γ t') ↔ arcDist L s t = arcDist L s' t') ↔
        ∃ (c : ℂ) (r : ℝ), L = 2 * Real.pi * r ∧ Set.range γ = Metric.sphere c r)) ∧
    (∀ (n : ℕ) (L : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin n)), 0 < L → Function.Periodic γ L → Continuous γ →
      (∀ s t s' t', arcDist L s t = arcDist L s' t' → dist (γ s) (γ t) = dist (γ s') (γ t')) →
      ∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ), Set.range γ ⊆ Metric.sphere c r) := by sorry

end OMA.S_mo_348289_c2
