-- corrects: oeis-a309516-c2
import Mathlib

/-!
OEIS A309516 (https://oeis.org/A309516), offset 0: the number of odd parts in the partitions of
`n` into 4 parts.

The definitions `parts4`, `oddParts`, and `a`, together with the triple-sum formula and the linear
recurrence for `n > 15`, are taken from `oeis-a309516-c2`. That edition omitted the conjectured
ordinary generating function from https://oeis.org/A309516:
  `x^4 * (4 - 5*x + 4*x^2 - 2*x^3 + 4*x^4 - 3*x^5 + 2*x^6) /`
  `  ((1 - x)^4 * (1 + x)^2 * (1 - x + x^2) * (1 + x^2) * (1 + x + x^2) * (1 + x^4))`.
Because the recurrence for `n > 15` alone leaves the 16 initial terms `a(0)..a(15)` unconstrained,
omitting the generating function makes the statement strictly weaker than the entry's full
conjecture.

This edition adds the full formal power series identity for `a` (cleared by its denominator, whose
constant term is `1` and hence is a unit in `ℚ⟦X⟧`, uniquely determining every term `a(n)` for
`n ≥ 0`), alongside the triple-sum formula and the recurrence for `n > 15`.
-/

namespace OMA.S_oeis_a309516_c3

open Finset PowerSeries

/-- The partitions of `n` into 4 parts, as quadruples `(x, y, z, w)` with
`1 ≤ x ≤ y ≤ z ≤ w` and `x + y + z + w = n`. -/
def parts4 (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter fun t =>
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2 ∧ t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = n

/-- The number of odd parts of a partition into 4 parts, counted with multiplicity. -/
def oddParts (t : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  [t.1, t.2.1, t.2.2.1, t.2.2.2].countP (fun x => x % 2 = 1)

/-- A309516: the number of odd parts in the partitions of `n` into 4 parts. -/
def a (n : ℕ) : ℕ := ∑ t ∈ parts4 n, oddParts t

/-- The triple-sum formula, the conjectured generating function, and the conjectured linear
recurrence for A309516. -/
theorem main :
    (∀ n : ℕ, a n = ∑ k ∈ Finset.Icc 1 (n / 4), ∑ j ∈ Finset.Icc k ((n - k) / 3),
      ∑ i ∈ Finset.Icc j ((n - j - k) / 2), (i % 2 + j % 2 + k % 2 + (n - i - j - k) % 2)) ∧
    (PowerSeries.mk (fun n => (a n : ℚ)) *
        ((1 - X) ^ 4 * (1 + X) ^ 2 * (1 - X + X ^ 2) * (1 + X ^ 2) * (1 + X + X ^ 2) *
          (1 + X ^ 4)) =
      X ^ 4 * (4 - 5 * X + 4 * X ^ 2 - 2 * X ^ 3 + 4 * X ^ 4 - 3 * X ^ 5 + 2 * X ^ 6)) ∧
    (∀ n : ℕ, 15 < n →
      (a n : ℤ) = 2 * a (n - 1) - a (n - 2) + a (n - 6) - 2 * a (n - 7) + 2 * a (n - 8) -
        2 * a (n - 9) + a (n - 10) - a (n - 14) + 2 * a (n - 15) - a (n - 16)) := by
  sorry

end OMA.S_oeis_a309516_c3
