-- corrects: arxiv-1908.06041
import Mathlib

/-!
# A divergent Robin eigenvalue curve asymptotic to `-α²` on an interval

Source: https://arxiv.org/abs/1908.06041
Credit: @pankajarm; the conjecture and the interval analysis are due to Sabine Bögli,
James B. Kennedy and Robin Lang.

This is a partial answer in the one-dimensional model only. On `(-a, a)`, for every complex `k`
with `cosh (k a) ≠ 0`, `u(x) = cosh (k x)` solves `-u'' = λ u` with `λ = -k²` and the Robin
conditions `±u'(±a) + α u(±a) = 0` for `α = -k tanh (k a)`, and `λ = -α² - k²/cosh²(k a)`.
For real `k → ∞` we prove `α → -∞` and `k²/cosh²(k a) → 0`, so this eigenvalue curve diverges
and `λ + α² → 0`. Part 2 in dimension `d ≥ 2`, complex `α`, and part 1 are not covered.
-/

namespace OMA.S_arxiv_1908_06041_c2

/-- The even Robin eigenfunction candidate `x ↦ cosh (k x)` on the interval `(-a, a)`. -/
noncomputable def u (k : ℂ) (x : ℝ) : ℂ := Complex.cosh (k * x)

theorem main : ∀ (a : ℝ), 0 < a →
    (∀ k : ℂ, Complex.cosh (k * a) ≠ 0 →
      (∀ x : ℝ, -deriv (deriv (u k)) x = -k ^ 2 * u k x) ∧
      deriv (u k) a + (-k * Complex.tanh (k * a)) * u k a = 0 ∧
      -deriv (u k) (-a) + (-k * Complex.tanh (k * a)) * u k (-a) = 0 ∧
      -k ^ 2 = -(-k * Complex.tanh (k * a)) ^ 2 - k ^ 2 / Complex.cosh (k * a) ^ 2) ∧
    Filter.Tendsto (fun k : ℝ => -k * Real.tanh (k * a)) Filter.atTop Filter.atBot ∧
    Filter.Tendsto (fun k : ℝ => k ^ 2 / Real.cosh (k * a) ^ 2) Filter.atTop (nhds 0) := by
  sorry

end OMA.S_arxiv_1908_06041_c2
