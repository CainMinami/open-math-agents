-- corrects: mo-391358
import Mathlib

/-!
Ornstein-Ulhenbeck like semigroup for the orthogonal group with a hypercontractive inequality,
https://mathoverflow.net/questions/391358
Credit: @pankajarm
Proved: on a probability space with measurable sets of arbitrarily small positive measure, no operator
`P` with `P 1_A ≥ c 1_A` for all measurable `A` (some fixed `c > 0`) satisfies `‖P f‖_q ≤ C ‖f‖_p` for
any `1 ≤ p < q < ∞` and any constant `C`. Haar measure on `O(n)` or `SO(n)`, `n ≥ 2`, has such sets (this
instance is not formalized). The hypothesis holds for a lazy chain `c I + (1 - c) K` with `K` positive,
and for `P_t = e^{-t} e^{tK}` with bounded generator `K - I`, with `c = e^{-t}`. So chains and
semigroups of these two forms cannot be the ones asked for. This is a background result: no hypercontractive
semigroup is constructed.
-/

namespace OMA.S_mo_391358_c2

open MeasureTheory

theorem main :
    ∀ (α : Type) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ],
      (∀ ε : ℝ, 0 < ε → ∃ s, MeasurableSet s ∧ 0 < μ s ∧ μ s < ENNReal.ofReal ε) →
      ∀ (P : (α → ℝ) → (α → ℝ)) (c : ℝ), 0 < c →
        (∀ s, MeasurableSet s → ∀ x,
          c * s.indicator (fun _ => (1 : ℝ)) x ≤ P (s.indicator (fun _ => (1 : ℝ))) x) →
        ∀ p q C : ℝ, 1 ≤ p → p < q → 0 ≤ C →
          ¬ ∀ f : α → ℝ, eLpNorm (P f) (ENNReal.ofReal q) μ ≤
              ENNReal.ofReal C * eLpNorm f (ENNReal.ofReal p) μ := by
  sorry

end OMA.S_mo_391358_c2
