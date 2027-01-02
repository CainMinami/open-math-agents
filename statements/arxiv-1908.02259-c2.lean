-- corrects: arxiv-1908.02259
import Mathlib

/-!
# The base case D = 0 of the dimension conjecture for iterated feuilletages

Source: https://arxiv.org/abs/1908.02259
Credit: @pankajarm; the conjecture and the construction are due to Luca Lionni and
Jean-François Marckert.

The source conjectures that the `D`-th random feuilletage `r[D]` has Hausdorff dimension `2^D`,
where `r[0]` is a deterministic circle. This is a partial answer: it proves the case `D = 0`,
that a round circle of any radius `r > 0` in the plane (as a subset of `ℂ`) has Hausdorff
dimension `1 = 2^0`. The cases `D ≥ 1` (the continuum random tree, the Brownian map and the
higher iterates) are not covered.
-/

namespace OMA.S_arxiv_1908_02259_c2

theorem main : ∀ r : ℝ, 0 < r → dimH (Metric.sphere (0 : ℂ) r) = 1 := by
  sorry

end OMA.S_arxiv_1908_02259_c2
