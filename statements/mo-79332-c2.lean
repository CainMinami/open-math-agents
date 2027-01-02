-- corrects: mo-79332
import Mathlib

/-! A finite coefficient test for sinc summability (MathOverflow 79332).
At level k ≥ 1 test the first k⁴ coefficients at the k⁵ + 1 equally spaced
points of [1/k, 2/k]. All entries of the row must approach the same value
uniformly as k grows. The test uses no infinite weighted sums. -/

namespace OMA.S_mo_79332_c2
open Filter
open scoped Topology

noncomputable def point (k j : ℕ) : ℝ := 1 / (k : ℝ) + j / (k : ℝ)^6

noncomputable def row (x : ℕ → ℂ) (k j : ℕ) : ℂ :=
  ∑ n ∈ Finset.range (k^4), (Real.sinc (n * point k j) : ℂ) * x n

theorem main : ∀ x : ℕ → ℂ, Summable (fun n => ‖x n‖ ^ 2) →
    (∀ h : ℝ, 0 < h → Summable (fun n : ℕ => (Real.sinc (n * h) : ℂ) * x n)) ∧
    (∀ L : ℂ, Tendsto (fun h : ℝ => ∑' n : ℕ, (Real.sinc (n * h) : ℂ) * x n)
      (𝓝[>] 0) (𝓝 L) ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k : ℕ in atTop, ∀ j : ℕ, j ≤ k^5 →
        dist (row x k j) L < ε) := by sorry

end OMA.S_mo_79332_c2
