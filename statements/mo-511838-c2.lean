-- corrects: mo-511838
import Mathlib

/-!
# Harmonic knapsack problem: explicit binomial family and exact gap formula

Source: https://mathoverflow.net/questions/511838

The question asks for the minimum positive gap `delta_n = 1 - sum_{i=2}^n c_i / i`
over nonnegative integer multiplicities `c_i` with `sum c_i / i < 1`, and for its
asymptotic size as `n -> infinity`.

What was wrong: the original statement `mo-511838` proved only the single concrete
example `n = 12` (`delta_12 = 1 / 3960`).

What changed: this edition formalizes the general infinite family from the MathOverflow
answer: for every even `k >= 2` (with `h = k / 2 + 1`) and every `N, n` satisfying
`h * N <= n` and `N >= k + 2 ^ k`, there is an explicit multiplicity function `c : N -> N`
whose harmonic sum over `Icc 2 n` equals exactly `1 - 1 / (h * N * choose (N - 1) k)`.
The exact asymptotic determination of `log (1 / delta_n)` remains open.
-/

namespace OMA.S_mo_511838_c2

/-- The sum of `c i` copies of `1 / i` over `2 <= i <= n`. -/
def sumOf (c : ℕ → ℕ) (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.Icc 2 n, (c i : ℚ) / i

/-- Infinite binomial family achieving gap `1 / ((k / 2 + 1) * N * C(N - 1, k))`. -/
theorem main :
    ∀ k N n : ℕ, 2 ≤ k → Even k → k + 2 ^ k ≤ N → (k / 2 + 1) * N ≤ n →
      ∃ c : ℕ → ℕ,
        sumOf c n = 1 - (1 : ℚ) / (((k / 2 + 1) * N * (N - 1).choose k : ℕ) : ℚ) ∧
        sumOf c n < 1 := by
  sorry

end OMA.S_mo_511838_c2
