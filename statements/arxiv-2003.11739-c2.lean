-- corrects: arxiv-2003.11739
import Mathlib

/-!
# The convex hull identity for the multiplier regions holds for every r > 1

Source: https://arxiv.org/abs/2003.11739
Credit: @pankajarm; Loukas Grafakos and Bae Jun Park, whose Lemma 8.2 proves this for 1 < r ≤ 2.

Partial answer. The region Gamma cut out by the subset inequalities
`Σ_{i∈J} (n/p_i - s_i) ≤ n(1 - 1/r)` equals the convex hull of the union of the regions Lambda_u,
for every `r > 1`, in particular for `r > 2`, and every `m ≥ 1`. This settles the convex geometry
step of the characterization in the range `r > 2`; whether Gamma is the exact boundedness region
of the multipliers for `r > 2` is not covered.
-/

namespace OMA.S_arxiv_2003_11739_c2

open scoped ENNReal

theorem main : ∀ (n m : ℕ), 0 < m → ∀ (r : ℝ), 1 < r →
    ∀ (p : Fin m → ℝ≥0∞),
    {s : Fin m → ℝ | ∀ J : Finset (Fin m),
        -((n : ℝ) * (1 - r⁻¹)) ≤ ∑ i ∈ J, (s i - n * ((p i)⁻¹).toReal)} =
      convexHull ℝ {s : Fin m → ℝ | ∃ u : Fin m,
        n * ((p u)⁻¹).toReal - n * (1 - r⁻¹) ≤ s u ∧
          ∀ i, i ≠ u → n * ((p i)⁻¹).toReal ≤ s i} := by
  sorry

end OMA.S_arxiv_2003_11739_c2
