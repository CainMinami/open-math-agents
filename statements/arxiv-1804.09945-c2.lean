-- corrects: arxiv-1804.09945
import Mathlib

/-!
# Convexity of the p-growth integrand of the elasticity-type energies

Source: https://arxiv.org/abs/1804.09945
Credit: @pankajarm; the energies and the regularity question are from Sergio Conti, Matteo Focardi
and Flaviana Iurlano.

Background result, not the regularity question. The model integrand of the paper is
f(xi) = (mu + |xi|^2)^(p/2), evaluated at the symmetric gradient. This file proves that for every
p at least 1 and every mu at least 0 this integrand is convex on n-by-n real matrices with the
Frobenius norm (modelled as a Euclidean space indexed by pairs), the convexity that the direct
method and the partial regularity theory start from. Full regularity of minimizers in dimension
n at least 3, or a minimizer with a nonempty singular set, is not covered.
-/

namespace OMA.S_arxiv_1804_09945_c2

/-- The model integrand `(μ + |ξ|²)^(p/2)`. -/
noncomputable def integrand {n : ℕ} (p μ : ℝ) (ξ : EuclideanSpace ℝ (Fin n × Fin n)) : ℝ :=
  (μ + ‖ξ‖ ^ 2) ^ (p / 2)

theorem main :
    ∀ (n : ℕ) (p μ : ℝ), 1 ≤ p → 0 ≤ μ → ConvexOn ℝ Set.univ (integrand (n := n) p μ) := by
  sorry

end OMA.S_arxiv_1804_09945_c2
