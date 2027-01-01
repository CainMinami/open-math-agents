-- corrects: oeis-a279879
import Mathlib

/-!
# OEIS A279879: x-axis of 2D Rule 213 read from the left edge, recurrence for n > 8

Source: https://oeis.org/A279879 (OEIS Foundation, CC BY-SA 4.0).
Credit: corrected version by @Masquer; the definitions are those of the former edition
(formalization by @longling12).

A279879 (offset 0): "Decimal representation of the x-axis, from the left edge to the origin,
of the n-th stage of growth of the two-dimensional cellular automaton defined by "Rule 213",
based on the 5-celled von Neumann neighborhood."
Data: 1, 2, 2, 12, 7, 56, 15, 240, 31, 992, 63, 4032, 127, ...
Formula section:
"Conjectures from Colin Barker, Dec 22 2016: (Start)
a(n) = 7*a(n-2)-14*a(n-4)+8*a(n-6) for n>6.
G.f.: (1 +2*x -5*x^2 -2*x^3 +7*x^4 -14*x^6 +8*x^8) /
((1 -x)*(1 +x)*(1 -2*x)*(1 +2*x)*(1 -2*x^2)).
(End)"

Formalization notes (as in the former edition). Stage zero has one ON cell at the origin. The
rule updates the whole integer plane using bit c + 2s of the rule number, with s the sum of
the four orthogonal neighbors and c the center. The x-axis is read in base 2 with the outer
endpoint most significant. The sequence starts at index 0. The ordinary generating function is
cross-multiplied in the ring of formal power series over the integers.

What changed. The former edition stated the recurrence for n > 6, as printed. The numerator of
the generating function has degree 8, so the recurrence can only hold from n = 9 on, and it
fails on the data at n = 8: a(8) = 31, while 7*a(6) - 14*a(4) + 8*a(2) = 105 - 98 + 16 = 23
(at n = 7 it holds: 7*56 - 14*12 + 8*2 = 240). This edition states it for n > 8, the range
named by the project's review of the former edition. The generating function is unchanged.
-/

namespace OMA.S_oeis_a279879_c2

open PowerSeries

def state : ℕ → ℤ → ℤ → Bool
  | 0, x, y => decide (x = 0 ∧ y = 0)
  | n + 1, x, y => Nat.testBit 213 ((state n x y).toNat + 2 *
      ((state n (x - 1) y).toNat + (state n (x + 1) y).toNat +
       (state n x (y - 1)).toNat + (state n x (y + 1)).toNat))

def a (n : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (n + 1), ((state n ((j : ℤ) - n) 0).toNat : ℤ) * 2 ^ (n - j)

theorem main :
    (∀ n : ℕ, 8 < n → a n = 7 * a (n - 2) - 14 * a (n - 4) + 8 * a (n - 6)) ∧
    (PowerSeries.mk a * ((1 - X) * (1 + X) * (1 - 2 * X) * (1 + 2 * X) * (1 - 2 * X ^ 2)) =
      (1 + 2 * X - 5 * X ^ 2 - 2 * X ^ 3 + 7 * X ^ 4 - 14 * X ^ 6 + 8 * X ^ 8 :
        PowerSeries ℤ)) := by
  sorry

end OMA.S_oeis_a279879_c2
