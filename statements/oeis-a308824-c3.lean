-- corrects: oeis-a308824-c2
import Mathlib

/-!
OEIS A308824: Sum of the fourth largest parts in the partitions of n into 5 parts.

Source URL: https://oeis.org/A308824

The OEIS entry A308824 (offset 0) defines a(n) as the sum of the fourth largest parts over all
partitions of n into 5 positive integer parts, with initial values
a(0) = a(1) = a(2) = a(3) = a(4) = 0, a(5) = 1, a(6) = 1, a(7) = 2, a(8) = 3, a(9) = 6, ...

The formula section records two conjectures:
1. G.f.: x^5 * (1 + x^3 + x^6) /
   ((1 - x)^6 * (1 + x)^3 * (1 + x^2)^2 * (1 + x + x^2 + x^3 + x^4)^2).
2. Recurrence: a(n) = a(n-1) + a(n-2) - a(n-3) + 2*a(n-4) - 4*a(n-6) + a(n-8) - 3*a(n-9)
   + 4*a(n-10) + 4*a(n-11) - 3*a(n-12) + a(n-13) - 4*a(n-15) + 2*a(n-17) - a(n-18)
   + a(n-19) + a(n-20) - a(n-21) for n > 20.

What this edition corrects over `oeis-a308824-c2`:
The previous edition `oeis-a308824-c2` defines `a n` directly on the partitions of `n` into 5
parts and states the quadruple-sum formula together with the order-21 linear recurrence for
`n > 20`. However, the recurrence for `n > 20` alone only reflects the denominator
`(1 - x)^6 * (1 + x)^3 * (1 + x^2)^2 * (1 + x + x^2 + x^3 + x^4)^2` and omits both the rational
generating function and the 21 initial values `a(0), ..., a(20)` required to identify the
numerator `x^5 * (1 + x^3 + x^6)`.

This edition reuses the partition definitions `IsPart5`, `parts5`, `fourthLargest`, and `a` from
`oeis-a308824-c2` and states both conjectured formulas in `main`:
- the full rational generating function identity in `PowerSeries ℤ` with the denominator cleared
  (the denominator has constant term `1` and is therefore a unit in `PowerSeries ℤ` and
  `PowerSeries ℚ`, so the cleared-denominator equality is equivalent to the rational generating
  function identity and determines all values `a(n)` for `n >= 0`);
- the order-21 linear recurrence for all `n > 20`.
-/

namespace OMA.S_oeis_a308824_c3

open Finset PowerSeries

/-- `(x, y, z, w, v)` is a partition of `n` into 5 parts, written in increasing order:
`1 ≤ x ≤ y ≤ z ≤ w ≤ v` and `x + y + z + w + v = n`. -/
def IsPart5 (n : ℕ) : ℕ × ℕ × ℕ × ℕ × ℕ → Prop
  | (x, y, z, w, v) => 1 ≤ x ∧ x ≤ y ∧ y ≤ z ∧ z ≤ w ∧ w ≤ v ∧ x + y + z + w + v = n

instance (n : ℕ) : DecidablePred (IsPart5 n) := fun t => by
  obtain ⟨x, y, z, w, v⟩ := t
  unfold IsPart5; infer_instance

/-- The partitions of `n` into 5 parts (each part is at most `n`). -/
def parts5 (n : ℕ) : Finset (ℕ × ℕ × ℕ × ℕ × ℕ) :=
  (Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n ×ˢ Icc 1 n).filter (IsPart5 n)

/-- The fourth largest part of a partition into 5 parts written in increasing order. -/
def fourthLargest : ℕ × ℕ × ℕ × ℕ × ℕ → ℕ
  | (_, y, _, _, _) => y

/-- A308824: the sum of the fourth largest parts of the partitions of `n` into 5 parts. -/
def a (n : ℕ) : ℕ := ∑ t ∈ parts5 n, fourthLargest t

/-- Both OEIS A308824 conjectures for the partition sum `a`: the rational generating function
(stated in `PowerSeries ℤ` with invertible denominator cleared) and the order-21 recurrence for
all `n > 20`. -/
theorem main :
    PowerSeries.mk (fun n => (a n : ℤ)) *
        ((1 - X) ^ 6 * (1 + X) ^ 3 * (1 + X ^ 2) ^ 2 *
          (1 + X + X ^ 2 + X ^ 3 + X ^ 4) ^ 2) =
      (X ^ 5 * (1 + X ^ 3 + X ^ 6) : PowerSeries ℤ) ∧
    (∀ n : ℕ, 20 < n →
      (a n : ℤ) = (a (n - 1) : ℤ) + (a (n - 2) : ℤ) - (a (n - 3) : ℤ) +
        2 * (a (n - 4) : ℤ) - 4 * (a (n - 6) : ℤ) + (a (n - 8) : ℤ) -
        3 * (a (n - 9) : ℤ) + 4 * (a (n - 10) : ℤ) + 4 * (a (n - 11) : ℤ) -
        3 * (a (n - 12) : ℤ) + (a (n - 13) : ℤ) - 4 * (a (n - 15) : ℤ) +
        2 * (a (n - 17) : ℤ) - (a (n - 18) : ℤ) + (a (n - 19) : ℤ) +
        (a (n - 20) : ℤ) - (a (n - 21) : ℤ)) := by
  sorry

end OMA.S_oeis_a308824_c3
