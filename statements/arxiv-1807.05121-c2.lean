-- corrects: arxiv-1807.05121
import Mathlib

/-!
# Rank and degree bookkeeping for the conjectured splitting types of syzygy bundles

Source: https://arxiv.org/abs/1807.05121
Credit: @pankajarm; the conjecture and the formulas are due to Christian Bopp and Michael Hoff
(Proposition 1.4, Theorem 3.1 quoted from Deopurkar and Patel, Conjecture 1).

The source conjectures (Conjecture 1) that for `g - 1 = nk` and a general cover in the syzygy
divisor `μ_i`, every syzygy bundle `N_j` (`1 ≤ j ≤ k - 3`) splits as `O(e-1)^m ⊕ O(e)^(R-2m) ⊕
O(e+1)^m` with `e = (n-1)(j+1)`, `m = C(k-4, j-1)`, `R = rk N_j`; hence all `μ_i` have the same
support. This is a partial, background result: it proves the numerical facts that make this
prediction consistent. The rank `k/(j+1) (k-2-j) C(k-2, j-1)` of Proposition 1.4 equals the integer
`rankNat k j`; the degree of Proposition 1.4 equals `e · R`, so the balanced type is `O(e)^R`; and
the predicted type has nonnegative multiplicities (`2m ≤ R`) and the same degree. The geometry,
including whether the divisors `μ_i` have the same support, is not covered.
-/

namespace OMA.S_arxiv_1807_05121_c2

/-- The rank of `N_j` as written in Proposition 1.4: `k/(j+1) · (k-2-j) · C(k-2, j-1)`. -/
def rankN (k j : ℕ) : ℚ :=
  (k : ℚ) / ((j : ℚ) + 1) * ((k : ℚ) - 2 - j) * (Nat.choose (k - 2) (j - 1) : ℚ)

/-- An integral expression for the rank: `(k-2-j) C(k-2, j-1) + j C(k-2, j+1)`. -/
def rankNat (k j : ℕ) : ℕ :=
  (k - 2 - j) * Nat.choose (k - 2) (j - 1) + j * Nat.choose (k - 2) (j + 1)

/-- The degree of `N_j` from Proposition 1.4: `(g-k-1)(k-2-j) C(k-2, j-1)`. -/
def degN (g k j : ℕ) : ℤ :=
  ((g : ℤ) - k - 1) * ((k : ℤ) - 2 - j) * (Nat.choose (k - 2) (j - 1) : ℤ)

theorem main : ∀ n k j : ℕ, 1 ≤ n → 1 ≤ j → j + 3 ≤ k →
    rankN k j = (rankNat k j : ℚ) ∧
    degN (n * k + 1) k j = ((n : ℤ) - 1) * ((j : ℤ) + 1) * (rankNat k j : ℤ) ∧
    2 * Nat.choose (k - 4) (j - 1) ≤ rankNat k j ∧
    (Nat.choose (k - 4) (j - 1) : ℤ) * (((n : ℤ) - 1) * ((j : ℤ) + 1) - 1) +
      ((rankNat k j : ℤ) - 2 * Nat.choose (k - 4) (j - 1)) * (((n : ℤ) - 1) * ((j : ℤ) + 1)) +
      (Nat.choose (k - 4) (j - 1) : ℤ) * (((n : ℤ) - 1) * ((j : ℤ) + 1) + 1) =
      degN (n * k + 1) k j := by
  sorry

end OMA.S_arxiv_1807_05121_c2
