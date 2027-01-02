-- corrects: mo-343613
import Mathlib

/-!
lower volume bound of submanifolds with small mean curvature integral data,
https://mathoverflow.net/questions/343613
Credit: @pankajarm

This is a partial answer: it refutes the bound for arbitrary smooth submanifolds and proves it, with the
best constant, for complete curves; complete submanifolds of dimension `n ≥ 2` are not covered.
(1) Counterexample to the question as written, for all `1 ≤ n ≤ p`: nothing says that `M` is
complete, and for every `c > 0` there is a smooth `n`-dimensional submanifold `M ∋ 0` of `ℝ^p` (a small
flat disc) whose mean curvature vector is `0` at every point, so that `∫ |H|^n = 0`, but
`vol(M ∩ B₁) < c`. `vol` is the normalized `n`-dimensional Hausdorff measure; `H` is the trace of the
second derivative at `0` of a local graph function over the tangent plane.
(2) Dimension `n = 1`, complete curves parametrized by arc length, `γ : ℝ → ℝ^p` of class `C²` with
`|γ'| = 1`, `γ(0) = 0`, where `H = γ''` and the length in `B₁` is the measure of the set of parameters
`t` with `γ(t) ∈ B₁` (the length of `M ∩ B₁` if `γ` is injective, or injective on a period).
Open curves: this length is at least `ω₁ = 2`, without any curvature hypothesis.
Closed curves, of any period `T > 0`: it is at least `2` as soon as `∫_{M ∩ B₁} |H| < 1`.
-/

namespace OMA.S_mo_343613_c2

open MeasureTheory
open scoped ContDiff

/-- Euclidean space `ℝ^d`. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Near `x`, the set `M` is the graph over its `n`-dimensional tangent plane `x + range L` of a smooth
normal-valued function `f` vanishing to first order at `0`, and `H` is the trace of the second
derivative of `f` at `0`, i.e. `M` has mean curvature vector `H` at `x`. -/
def HasMeanCurvatureAt (n : ℕ) {p : ℕ} (M : Set (E p)) (x H : E p) : Prop :=
  ∃ (U : Set (E n)) (V : Set (E p)) (L : E n →ₗᵢ[ℝ] E p) (f : E n → E p),
    IsOpen U ∧ 0 ∈ U ∧ IsOpen V ∧ x ∈ V ∧
    ContDiffOn ℝ ∞ f U ∧ f 0 = 0 ∧ fderiv ℝ f 0 = 0 ∧
    (∀ u ∈ U, ∀ v : E n, inner ℝ (f u) (L v) = 0) ∧
    (fun u : E n => x + L u + f u) '' U = M ∩ V ∧
    H = ∑ i : Fin n, iteratedFDeriv ℝ 2 f 0 (fun _ => EuclideanSpace.single i 1)

theorem main :
    (∀ n p : ℕ, 1 ≤ n → n ≤ p → ∀ c : ENNReal, 0 < c →
      ∃ M : Set (E p), (0 : E p) ∈ M ∧ (∀ x ∈ M, HasMeanCurvatureAt n M x 0) ∧
        (Measure.euclideanHausdorffMeasure n : Measure (E p)) (M ∩ Metric.ball 0 1) < c) ∧
    (∀ (p : ℕ) (γ : ℝ → E p), ContDiff ℝ 2 γ → (∀ t, ‖deriv γ t‖ = 1) → γ 0 = 0 →
      2 ≤ volume {t : ℝ | γ t ∈ Metric.ball (0 : E p) 1} ∧
      ∀ T : ℝ, 0 < T → Function.Periodic γ T →
        ∫ t in {t : ℝ | t ∈ Set.Ico 0 T ∧ γ t ∈ Metric.ball (0 : E p) 1},
          ‖deriv (deriv γ) t‖ < 1 →
        2 ≤ volume {t : ℝ | t ∈ Set.Ico 0 T ∧ γ t ∈ Metric.ball (0 : E p) 1}) := by sorry

end OMA.S_mo_343613_c2
