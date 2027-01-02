-- corrects: mo-365715
import Mathlib

/-!
"The contraction principle in quasi metric spaces", https://mathoverflow.net/questions/365715
Credit: @pankajarm
Background result: the question asks for a copy of Bakhtin's 1989 paper, or for the reason why quasi-metric (now: b-metric)
spaces were introduced; neither the paper nor its history is given here. `main` proves standard facts on how b-metrics,
with `d x z ≤ s * (d x y + d y z)`, relate to metrics. (1) If `d` is a b-metric with constant `s ≥ 1`, then for
`p = log 2 / log (3 s ^ 2)`, which lies in `(0, 1]`, there is a metric `ρ` with `ρ ≤ d ^ p ≤ 2 ρ`, and every contraction
`T` for `d` has an iterate that is a contraction for `ρ`. (2) For a metric and `r ≥ 1`, the power `dist ^ r` is a
b-metric with constant `2 ^ (r - 1)`. (3) On the real line no smaller constant works for `|x - y| ^ r`.
Part (1) is the known metrization theorem for quasi-metrics (Frink; Paluszyński and Stempak); the proof uses
the metrization lemma for uniform spaces in Mathlib.
-/

namespace OMA.S_mo_365715_c2

/-- `d` is a b-metric on `X` with constant `s` (Bakhtin's quasi-metric). -/
structure IsBMetric {X : Type} (d : X → X → ℝ) (s : ℝ) : Prop where
  nonneg : ∀ x y, 0 ≤ d x y
  eq_zero_iff : ∀ x y, d x y = 0 ↔ x = y
  symm : ∀ x y, d x y = d y x
  relaxed_triangle : ∀ x y z, d x z ≤ s * (d x y + d y z)

/-- `T` is a contraction for the distance function `d`. -/
def IsContraction {X : Type} (d : X → X → ℝ) (T : X → X) : Prop :=
  ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ x y, d (T x) (T y) ≤ q * d x y

theorem main :
    (∀ (X : Type) (d : X → X → ℝ) (s : ℝ), 1 ≤ s → IsBMetric d s →
      0 < Real.log 2 / Real.log (3 * s ^ 2) ∧ Real.log 2 / Real.log (3 * s ^ 2) ≤ 1 ∧
      ∃ ρ : X → X → ℝ, IsBMetric ρ 1 ∧
        (∀ x y, ρ x y ≤ d x y ^ (Real.log 2 / Real.log (3 * s ^ 2)) ∧
          d x y ^ (Real.log 2 / Real.log (3 * s ^ 2)) ≤ 2 * ρ x y) ∧
        ∀ T : X → X, IsContraction d T → ∃ k : ℕ, 0 < k ∧ IsContraction ρ T^[k]) ∧
    (∀ (X : Type) [MetricSpace X] (r : ℝ), 1 ≤ r →
      IsBMetric (fun x y : X => dist x y ^ r) (2 ^ (r - 1))) ∧
    (∀ r s : ℝ, 1 ≤ r → IsBMetric (fun x y : ℝ => |x - y| ^ r) s → 2 ^ (r - 1) ≤ s) := by sorry

end OMA.S_mo_365715_c2
