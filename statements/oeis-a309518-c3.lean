-- corrects: oeis-a309518-c2
import Mathlib

/-!
OEIS A309518: Number of even parts in the partitions of n into 4 parts.

Source URL: https://oeis.org/A309518

The OEIS entry A309518 (offset 0) defines `a(n)` as the total number of even parts (counted with
multiplicity) across all partitions of `n` into 4 positive integer parts, with initial values
`0, 0, 0, 0, 0, 1, 2, 5, 8, 10, 14, 19, 24, 32, 40, ...` for `n = 0, 1, ..., 14`.

The formula section of A309518 gives:
1. The triple-sum formula:
   `a(n) = Sum_{k=1..floor(n/4)} Sum_{j=k..floor((n-k)/3)} Sum_{i=j..floor((n-j-k)/2)}`
   `(((i-1) mod 2) + ((j-1) mod 2) + ((k-1) mod 2) + ((n-i-j-k-1) mod 2))`.
2. Conjectured rational generating function:
   `x^5 * (1 - x + 3*x^2 - 3*x^3 + 2*x^4) /`
   `((1 - x)^4 * (1 + x) * (1 - x + x^2) * (1 + x^2) * (1 + x + x^2) * (1 + x^4))`.
3. Conjectured order-15 linear recurrence:
   `a(n) = 3*a(n-1) - 4*a(n-2) + 4*a(n-3) - 4*a(n-4) + 4*a(n-5) - 3*a(n-6) + a(n-7) + a(n-8)`
   `- 3*a(n-9) + 4*a(n-10) - 4*a(n-11) + 4*a(n-12) - 4*a(n-13) + 3*a(n-14) - a(n-15)`.

What this edition corrects over `oeis-a309518-c2`:
The previous edition `oeis-a309518-c2` faithfully defines `parts4`, `evenParts`, and `a` on the
partitions of `n` into 4 parts, and states the triple-sum formula together with the order-15
recurrence for `n > 14`. However, it omits the conjectured rational generating function (and its
numerator `x^5 * (1 - x + 3*x^2 - 3*x^3 + 2*x^4)`) as well as the 15 initial values
`a(0), ..., a(14)` needed to fix the sequence uniquely from the recurrence.

This edition reuses the definitions `parts4`, `evenParts`, and `a` from `oeis-a309518-c2` and
states all four parts in `main`:
- the triple-sum formula for every `n`;
- the conjectured rational generating function in `PowerSeries ℤ` with the denominator cleared
  (the denominator has constant term `1`, so it is a unit in `PowerSeries ℤ` and `PowerSeries ℚ`,
  making the cleared-denominator equality equivalent to the rational generating function identity
  and determining every term `a(n)` for `n ≥ 0`);
- the order-15 linear recurrence for all `n > 14`;
- the 15 initial values `a(0), ..., a(14)`.
-/

namespace OMA.S_oeis_a309518_c3

open Finset PowerSeries

/-- The partitions of `n` into 4 parts, as quadruples `(x, y, z, w)` with
`1 ≤ x ≤ y ≤ z ≤ w` and `x + y + z + w = n`. -/
def parts4 (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter fun t =>
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2.1 ∧ t.2.2.1 ≤ t.2.2.2 ∧ t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = n

/-- The number of even parts of a partition into 4 parts, counted with multiplicity. -/
def evenParts (t : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  [t.1, t.2.1, t.2.2.1, t.2.2.2].countP (fun x => x % 2 = 0)

/-- A309518: the number of even parts in the partitions of `n` into 4 parts. -/
def a (n : ℕ) : ℕ := ∑ t ∈ parts4 n, evenParts t

/-- The triple-sum formula, rational generating function (with invertible denominator cleared in
`PowerSeries ℤ`), order-15 linear recurrence for `n > 14`, and initial values `a(0), ..., a(14)`
for OEIS A309518. -/
theorem main :
    (∀ n : ℕ, a n = ∑ k ∈ Finset.Icc 1 (n / 4), ∑ j ∈ Finset.Icc k ((n - k) / 3),
      ∑ i ∈ Finset.Icc j ((n - j - k) / 2),
        ((i - 1) % 2 + (j - 1) % 2 + (k - 1) % 2 + (n - i - j - k - 1) % 2)) ∧
    (PowerSeries.mk (fun n => (a n : ℤ)) *
        ((1 - X) ^ 4 * (1 + X) * (1 - X + X ^ 2) * (1 + X ^ 2) * (1 + X + X ^ 2) * (1 + X ^ 4)) =
      (X ^ 5 * (1 - X + 3 * X ^ 2 - 3 * X ^ 3 + 2 * X ^ 4) : PowerSeries ℤ)) ∧
    (∀ n : ℕ, 14 < n →
      (a n : ℤ) = 3 * a (n - 1) - 4 * a (n - 2) + 4 * a (n - 3) - 4 * a (n - 4) + 4 * a (n - 5) -
        3 * a (n - 6) + a (n - 7) + a (n - 8) - 3 * a (n - 9) + 4 * a (n - 10) - 4 * a (n - 11) +
        4 * a (n - 12) - 4 * a (n - 13) + 3 * a (n - 14) - a (n - 15)) ∧
    ((List.range 15).map a = [0, 0, 0, 0, 0, 1, 2, 5, 8, 10, 14, 19, 24, 32, 40]) := by
  sorry

end OMA.S_oeis_a309518_c3
