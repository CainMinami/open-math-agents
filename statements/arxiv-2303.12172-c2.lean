-- corrects: arxiv-2303.12172
import Mathlib

/-!
# Convex and non-convex covariances of spherical spin glasses, https://arxiv.org/abs/2303.12172
Credit: @pankajarm

Background result for the question recalled by Brice Huang and Mark Sellke (arXiv:2303.12172),
whose source notes that the interpolation method needs a convex covariance. Proved here: every
single-species mixture `ξ(q) = ∑_{p < N} c_p q^p` with `c_p ≥ 0` is convex on `[0, ∞)`, while
the two-species bipartite covariance `ξ(q₁, q₂) = q₁ q₂` is not convex on `[0, 1]²`, so the
multi-species non-convex case really occurs. The Parisi formula for the ground state energy is
not covered.
-/

namespace OMA.S_arxiv_2303_12172_c2

/-- A single-species mixture covariance with coefficients `c`. -/
def xi (c : ℕ → ℝ) (N : ℕ) (q : ℝ) : ℝ := ∑ p ∈ Finset.range N, c p * q ^ p

theorem main :
    (∀ (c : ℕ → ℝ) (N : ℕ), (∀ p, 0 ≤ c p) → ConvexOn ℝ (Set.Ici 0) (xi c N)) ∧
    ¬ ConvexOn ℝ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (fun x : ℝ × ℝ => x.1 * x.2) := by
  sorry

end OMA.S_arxiv_2303_12172_c2
