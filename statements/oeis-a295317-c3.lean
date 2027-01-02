-- corrects: oeis-a295317-c2
import Mathlib

/-!
# A295317: Generating function and recurrence for sums of products over partitions of n into two distinct parts with odd smaller part

Source: https://oeis.org/A295317

The OEIS entry A295317 (offset 1) defines `a(n)` as the sum of the products of the smaller and
larger parts of the partitions of `n` into two distinct parts with the smaller part odd, and lists:
- the sum formula `a(n) = Sum_{i=1..floor((n-1)/2)} i * (n - i) * (i mod 2)`;
- the conjectured generating function
  `x^3*(2 + x + x^2 + x^3 + 7*x^4 + x^5 + x^6 + x^7 + x^8) / ((1 - x)^4*(1 + x)^3*(1 + x^2)^3)`;
- the conjectured recurrence
  `a(n) = a(n-1) + 3*a(n-4) - 3*a(n-5) - 3*a(n-8) + 3*a(n-9) + a(n-12) - a(n-13)` for `n > 13`.

The prior edition `oeis-a295317-c2` defines `parts2` and `a` over the partitions and states the
sum formula and the recurrence for `n > 13`, but omits the generating function conjecture (and the
initial-term conditions determining the numerator polynomial).

This edition retains the definitions `parts2` and `a` and both conjuncts from `oeis-a295317-c2`,
and adds the conjectured generating function as a formal power series identity in `PowerSeries ℤ`
with the denominator cleared to the left-hand side. Because the denominator has constant term `1`,
it is a unit in `PowerSeries ℤ`, so this identity is equivalent to the rational generating function
and determines all initial terms (`a 0 = 0` holds directly from `parts2 0 = ∅`, matching offset 1).
-/

namespace OMA.S_oeis_a295317_c3

open Finset

/-- The partitions of `n` into two distinct parts, as pairs `(x, y)` with `1 ≤ x < y` and
`x + y = n`. -/
def parts2 (n : ℕ) : Finset (ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n).filter fun t => t.1 < t.2 ∧ t.1 + t.2 = n

/-- A295317: the sum of the products of the smaller and larger parts of the partitions of `n`
into two distinct parts with the smaller part odd. -/
def a (n : ℕ) : ℕ := ∑ t ∈ (parts2 n).filter (fun t => t.1 % 2 = 1), t.1 * t.2

/-- The sum formula, conjectured rational generating function, and conjectured linear recurrence
for A295317. -/
theorem main :
    (∀ n : ℕ, a n = ∑ i ∈ Finset.Icc 1 ((n - 1) / 2), i * (n - i) * (i % 2)) ∧
    (PowerSeries.mk (fun n => (a n : ℤ)) *
        ((1 - PowerSeries.X) ^ 4 * (1 + PowerSeries.X) ^ 3 * (1 + PowerSeries.X ^ 2) ^ 3) =
      PowerSeries.X ^ 3 *
        (2 + PowerSeries.X + PowerSeries.X ^ 2 + PowerSeries.X ^ 3 +
          7 * PowerSeries.X ^ 4 + PowerSeries.X ^ 5 + PowerSeries.X ^ 6 +
          PowerSeries.X ^ 7 + PowerSeries.X ^ 8)) ∧
    (∀ n : ℕ, 13 < n →
      (a n : ℤ) = a (n - 1) + 3 * a (n - 4) - 3 * a (n - 5) - 3 * a (n - 8) + 3 * a (n - 9) +
        a (n - 12) - a (n - 13)) := by
  sorry

end OMA.S_oeis_a295317_c3
