-- corrects: oeis-a302393-c2
import Mathlib

/-!
OEIS A302393: Number of even parts in the partitions of 3n into 3 parts.

Source URL: https://oeis.org/A302393

The OEIS entry A302393 (offset 1) defines a(n) as the total number of even parts, counted with
multiplicity, across all partitions of 3n into 3 positive integer parts, with initial values
a(1) = 0, a(2) = 5, a(3) = 8, a(4) = 18, a(5) = 24, a(6) = 41, a(7) = 50, a(8) = 72, ...
(and naturally a(0) = 0, as 0 has no partition into 3 positive parts).

The formula section records two conjectures:
1. G.f.: x^2 * (5 + 3*x + 5*x^2 + 3*x^3 + 2*x^4) / ((1 - x)^3 * (1 + x)^2 * (1 + x^2)).
2. Recurrence: a(n) = a(n-1) + a(n-2) - a(n-3) + a(n-4) - a(n-5) - a(n-6) + a(n-7) for n > 7.

What this edition corrects over `oeis-a302393-c2`:
The previous edition `oeis-a302393-c2` defines `a n` directly on the partitions of `3 * n` into
3 parts and proves the double-sum reformulation together with the linear recurrence for `n > 7`.
However, the recurrence for `n > 7` alone only matches the denominator
`(1 - x)^3 * (1 + x)^2 * (1 + x^2)` and omits both the rational generating function and the
initial values `a(0), ..., a(7)` required to determine its numerator
`x^2 * (5 + 3*x + 5*x^2 + 3*x^3 + 2*x^4)`.

This edition reuses the definitions `parts3`, `evenParts`, and `a` from `oeis-a302393-c2` and
states both conjectured formulas in `main`:
- the full generating function identity in `PowerSeries ℤ` with the denominator cleared
  (note that `(1 - X)^3 * (1 + X)^2 * (1 + X^2)` has constant term `1` and is therefore a unit in
  `PowerSeries ℤ` and `PowerSeries ℚ`, so the cleared-denominator equality is equivalent to the
  rational generating function identity, and since `a 0 = 0`, `PowerSeries.mk (fun n => (a n : ℤ))`
  equals `∑_{n ≥ 1} a(n) X^n`);
- the linear recurrence for all `n > 7`.
-/

namespace OMA.S_oeis_a302393_c3

open Finset PowerSeries

/-- The partitions of `m` into 3 parts, as triples `(x, y, z)` with `1 ≤ x ≤ y ≤ z` and
`x + y + z = m`. -/
def parts3 (m : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  (Icc 1 m ×ˢ Icc 1 m ×ˢ Icc 1 m).filter fun t =>
    t.1 ≤ t.2.1 ∧ t.2.1 ≤ t.2.2 ∧ t.1 + t.2.1 + t.2.2 = m

/-- The number of even parts of a partition into 3 parts, counted with multiplicity. -/
def evenParts (t : ℕ × ℕ × ℕ) : ℕ :=
  [t.1, t.2.1, t.2.2].countP (fun x => x % 2 = 0)

/-- A302393: the number of even parts in the partitions of `3 * n` into 3 parts. -/
def a (n : ℕ) : ℕ := ∑ t ∈ parts3 (3 * n), evenParts t

/-- Both OEIS A302393 conjectures for the partition count `a`: the rational generating function
(stated in `PowerSeries ℤ` with invertible denominator cleared) and the order-7 recurrence for
all `n > 7`. -/
theorem main :
    PowerSeries.mk (fun n => (a n : ℤ)) *
        ((1 - X) ^ 3 * (1 + X) ^ 2 * (1 + X ^ 2)) =
      X ^ 2 * (5 + 3 * X + 5 * X ^ 2 + 3 * X ^ 3 + 2 * X ^ 4) ∧
    (∀ n : ℕ, 7 < n →
      (a n : ℤ) = (a (n - 1) : ℤ) + (a (n - 2) : ℤ) - (a (n - 3) : ℤ) +
        (a (n - 4) : ℤ) - (a (n - 5) : ℤ) - (a (n - 6) : ℤ) + (a (n - 7) : ℤ)) := by
  sorry

end OMA.S_oeis_a302393_c3
