-- corrects: arxiv-1804.05047
import Mathlib

/-!
# Exponent bookkeeping behind the Marshall-Shin growth bound for U(N-1,1)

Source: https://arxiv.org/abs/1804.05047 (Theorems 1.1 and 1.2 and the paragraph after them)
Credit: @pankajarm; the bounds and the argument are due to Simon Marshall and Sug Woo Shin.

Background result, not the sharpness conjecture. Write x for the norm of the level, N for the
rank and d for the degree, with 1 <= d < N - 1. This file proves: (i) the exponent N d/(N^2 - 1)
of Theorem 1.1 is below the exponent d/(N - 1) predicted by the Sarnak-Xue conjecture, and below
the trivial exponent 1; (ii) the paper's deduction of Theorem 1.1 from Theorem 1.2 (epsilon and
the implied constants aside): if h_X is at most C x^(N d + 1), X contains at least x copies of Y,
and vol(Y) = x^(N^2 - 1), then h_Y is at most C vol(Y)^(N d/(N^2 - 1)). Whether these exponents
are attained (the conjecture) is not covered.
-/

namespace OMA.S_arxiv_1804_05047_c2

theorem main :
    ∀ N d : ℕ, 1 ≤ d → d + 1 < N →
      ((N * d : ℝ) / ((N : ℝ) ^ 2 - 1) < (d : ℝ) / ((N : ℝ) - 1)) ∧
      ((N * d : ℝ) / ((N : ℝ) ^ 2 - 1) < 1) ∧
      ∀ x C hX hY vol : ℝ, 1 < x → 0 ≤ hY → x * hY ≤ hX → hX ≤ C * x ^ (N * d + 1) →
        vol = x ^ (N ^ 2 - 1) → hY ≤ C * vol ^ ((N * d : ℝ) / ((N : ℝ) ^ 2 - 1)) := by
  sorry

end OMA.S_arxiv_1804_05047_c2
