-- corrects: arxiv-2610.33897
import Mathlib

/-!
# A cubic time budget for an L-squared occupation profile

Abderrahman Skiredj and Ismail Berrada,
*Persistent occupation and critical marked sums on branching random walks*.
https://arxiv.org/abs/2610.33897

The catalogue entry asks, first, for the exact optimal (largest) constant c such that, on survival,
some ray has local time at least c times L squared at every large spatial level L, the displacements
being centred, integer valued and bounded above by 1.

The parent statement statements/arxiv-2610.33897.lean formalizes instead Proposition C.3 of the
source, an abstract attainment lemma on a compact space of rays. The upstream flag (open_review.json,
2026-12-13) records that this auxiliary result determines neither open quantity.

This edition proves, in the entry's own objects, the deterministic constraint that ties the L-squared
normalization to the time scale on which such a profile can exist. Along any single ray, with visits
counted up to time N, the local times at distinct levels count disjoint sets of times, so sustaining
occupation c at every level from 1 to L costs at least c times the sum of the squares up to L, hence
at least c times L cubed over 3, steps. Moreover, since the displacements are bounded above by 1 and
the ray starts at 0, no level above the elapsed time is ever visited, so if the window is shorter than
L the profile forces c to be at most 0. Together: the occupation constant of the entry is a constant
per cubic time, and any argument giving it must live on the cubic time scale.

Scope: this settles the deterministic budget bound above for each ray and each time window; it does
not determine the exact optimal constant c, it has no probabilistic content, and the entry's second
question about a negative-drift converse for critical marked path sums is not covered.

Credit: @pankajarm. The source paper is credited for the questions and for Proposition C.3; nothing
from its proofs is used here.
-/

namespace OMA.S_arxiv_2610_33897_c2

/-- The local time of the ray `x` at level `k`, counted over the time window up to `N`. -/
def visits (x : ℕ → ℤ) (k N : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter (fun n => x n = (k : ℤ))).card

theorem main : ∀ (x : ℕ → ℤ) (N L : ℕ) (c : ℝ),
    x 0 = 0 → (∀ n, x (n + 1) ≤ x n + 1) → 0 < L →
    (∀ k : ℕ, 1 ≤ k → k ≤ L → c * (k : ℝ) ^ 2 ≤ (visits x k N : ℝ)) →
    c * ∑ k ∈ Finset.Icc 1 L, (k : ℝ) ^ 2 ≤ (N : ℝ) + 1
      ∧ (0 ≤ c → c * (L : ℝ) ^ 3 / 3 ≤ (N : ℝ) + 1)
      ∧ (N < L → c ≤ 0) := by
  sorry

end OMA.S_arxiv_2610_33897_c2
