-- corrects: arxiv-2005.07581
import Mathlib

/-!
# Pointwise convergence for the periodic Schrödinger equation, the regime s > 1/2 (d = 1)

Source: https://arxiv.org/abs/2005.07581
Credit: @pankajarm; the conjecture is due to Daniel Eceizabarrena and Renato Lucà.

Background result, for `d = 1` only. The datum on the circle is given by its Fourier coefficients
`c k`, with `H^s` condition `∑ (1 + k^2)^s |c k|^2 < ∞`, and `sol c t x = ∑ c k exp(i(k x - k^2 t))`
is the solution of the periodic Schrödinger equation. We prove that for `s > 1/2` the solution
converges to the datum as `t → 0` at every point `x`. This regime lies above the conjectured
threshold `(2 - α)/4` and above the known sufficient threshold; the open range
`(2 - α)/4 < s ≤ (3 - α)/6` and all `d ≥ 2` are not covered.
-/

namespace OMA.S_arxiv_2005_07581_c2

/-- The solution `e^{itΔ} f (x) = ∑ c k exp(i(k x - k^2 t))` on the circle. -/
noncomputable def sol (c : ℤ → ℂ) (t x : ℝ) : ℂ :=
  ∑' k : ℤ, c k * Complex.exp ((((k : ℝ) * x - (k : ℝ) ^ 2 * t : ℝ) : ℂ) * Complex.I)

theorem main : ∀ (s : ℝ) (c : ℤ → ℂ), 1 / 2 < s →
    Summable (fun k : ℤ => (1 + (k : ℝ) ^ 2) ^ s * ‖c k‖ ^ 2) →
    Summable (fun k : ℤ => ‖c k‖) ∧
    ∀ x : ℝ, Filter.Tendsto (fun t => sol c t x) (nhds 0) (nhds (sol c 0 x)) := by
  sorry

end OMA.S_arxiv_2005_07581_c2
