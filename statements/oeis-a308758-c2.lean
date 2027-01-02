-- corrects: oeis-a308758
import Mathlib

/-!
# A308758: Sum of the third largest parts of the partitions of n into 4 parts

Source: https://oeis.org/A308758

This corrected edition fixes `oeis-a308758`, which bypassed the combinatorial definition of
4-part partitions and defined `a(n)` directly via iterated `accumulate`/`weighted` gap sums.
Here `partitions4 n` is defined directly as the set of weakly increasing 4-tuples of positive
integers summing to `n`, and `a n` is the sum of the third largest (i.e., second smallest) part
over all `t ∈ partitions4 n`.

The theorem `main` states Colin Barker's conjectures (Jun 23 2019) from OEIS A308758:
1. The rational generating function identity
   `((1 - X)^5 * (1 + X)^3 * (1 + X^2)^2 * (1 + X + X^2)^2) * ∑ a(n) X^n = X^4 * (1 + X + X^2 + X^3 + X^4 + X^5 + X^6)`.
2. The order-16 linear recurrence for `a n` for all `n > 15`.

Not covered: the triple-sum formula and the difference formula in terms of A308775, A308733,
A308759, and A308760 listed in OEIS A308758.

Credit: @yhay81
-/

namespace OMA.S_oeis_a308758_c2

/-- The set of partitions of `n` into 4 positive parts, represented as weakly increasing
4-tuples `(p₁, p₂, p₃, p₄)` with `1 ≤ p₁ ≤ p₂ ≤ p₃ ≤ p₄` and `p₁ + p₂ + p₃ + p₄ = n`. -/
def partitions4 (n : ℕ) : Finset (Fin (n + 1) × Fin (n + 1) × Fin (n + 1) × Fin (n + 1)) :=
  Finset.univ.filter fun t =>
    1 ≤ t.1.val ∧ t.1.val ≤ t.2.1.val ∧ t.2.1.val ≤ t.2.2.1.val ∧ t.2.2.1.val ≤ t.2.2.2.val ∧
    t.1.val + t.2.1.val + t.2.2.1.val + t.2.2.2.val = n

/-- `a n` is the sum of the third largest (second smallest) parts `p₂` over all 4-part
partitions of `n`. -/
def a (n : ℕ) : ℕ :=
  ∑ t ∈ partitions4 n, t.2.1.val

theorem main :
    (let x := (PowerSeries.X : PowerSeries ℤ)
     ((1 - x) ^ 5 * (1 + x) ^ 3 * (1 + x ^ 2) ^ 2 * (1 + x + x ^ 2) ^ 2) *
       PowerSeries.mk (fun n => (a n : ℤ)) =
       x ^ 4 * (1 + x + x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5 + x ^ 6)) ∧
    (∀ n : ℕ, 15 < n →
      (a n : ℤ) = (a (n - 2) : ℤ) + 2 * (a (n - 3) : ℤ) + 2 * (a (n - 4) : ℤ)
        - 2 * (a (n - 5) : ℤ) - 3 * (a (n - 6) : ℤ) - 4 * (a (n - 7) : ℤ)
        + 4 * (a (n - 9) : ℤ) + 3 * (a (n - 10) : ℤ) + 2 * (a (n - 11) : ℤ)
        - 2 * (a (n - 12) : ℤ) - 2 * (a (n - 13) : ℤ) - (a (n - 14) : ℤ)
        + (a (n - 16) : ℤ)) := by
  sorry

end OMA.S_oeis_a308758_c2
