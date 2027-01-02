-- corrects: arxiv-2302.10378
import Mathlib

/-!
# Infinite family of nonsingular symmetric matrix pencils for Lemma 3.3 of arXiv:2302.10378

Source: https://arxiv.org/abs/2302.10378 (Mumtaz Hussain and Johannes Schleischitz,
"The Baker-Schmidt problem for dual approximation and some classes of functions", Lemma 3.3)
Credit: @yhay81

The parent statement `arxiv-2302.10378` only verified two fixed small matrices `M_{2,4}`
(2 × 2, `l = 2`) and `M_{3,7}` (4 × 4, `l = 3`) from display (5) and Example 3.4.
This corrected edition generalizes from those two finite examples to an infinite family
of symmetric nonsingular matrix pencils of size `2^k × 2^k` in `l = k + 1` real variables
(giving good pairs `(l, n) = (k + 1, 2^k + k + 1)` for all `k : ℕ`):

For every `k : ℕ`, there exists a symmetric `2^k × 2^k` matrix pencil `M : (Fin (k + 1) → ℝ) →
Matrix (Fin k → Bool) (Fin k → Bool) ℝ` such that for all `z : Fin (k + 1) → ℝ`:
1. `(M z).IsSymm`,
2. every entry `M z i j` lies in `{0, z v, -z v}` for some `v : Fin (k + 1)`,
3. `M z * M z = (∑ v : Fin (k + 1), z v ^ 2) • 1`,
4. `z ≠ 0 → (M z).det ≠ 0`.

Not covered: the metric Khintchine-Jarník/Baker-Schmidt theorem (Theorem 1.1) and the
analytic implication of Lemma 3.3 from nonvanishing Hessian determinant to dual approximation.
-/

namespace OMA.S_arxiv_2302_10378_c2

theorem main :
    ∀ k : ℕ, ∃ M : (Fin (k + 1) → ℝ) → Matrix (Fin k → Bool) (Fin k → Bool) ℝ,
      ∀ z : Fin (k + 1) → ℝ,
        (M z).IsSymm ∧
        (∀ i j, M z i j = 0 ∨ ∃ v : Fin (k + 1), M z i j = z v ∨ M z i j = -z v) ∧
        M z * M z = (∑ v : Fin (k + 1), z v ^ 2) • (1 : Matrix (Fin k → Bool) (Fin k → Bool) ℝ) ∧
        (z ≠ 0 → (M z).det ≠ 0) := by
  sorry

end OMA.S_arxiv_2302_10378_c2
