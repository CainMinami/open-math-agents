-- corrects: oeis-a261957
import Mathlib

/-!
# A261957: Barker's recurrence and g.f. for the (vertex to side, side to side) triangle expansion

Source: https://oeis.org/A261957 (offset 0), Kival Ngaokrajang, Sep 06 2015: start with a single
equilateral triangle; for odd n add triangles by the "vertex to side" version, for even n by the
"side to side" version; a(n) is the number of triangles added in the n-th generation.
Data: 1, 3, 9, 12, 24, 12, 24, 18, 36, 33, 57, 45, 81, ...
Conjectures from Colin Barker, Sep 10 2015:
  a(n) = a(n-2)+a(n-8)-a(n-10) for n>14.
  G.f.: (3*x^14+9*x^13-9*x^12-3*x^11-13*x^10-12*x^9-11*x^8-6*x^7-15*x^4-9*x^3-8*x^2-3*x-1) /
        ((x-1)^2*(x+1)^2*(x^2+1)*(x^4+1)).

Correction. The printed g.f. has the wrong overall sign: its numerator has constant term -1 and its
denominator has constant term 1, so its expansion is -1, -3, -9, -12, ..., the negatives of the
terms. The g.f. is stated here with the opposite sign, after multiplying by the denominator. The
recurrence, with its printed range n > 14, is unchanged, and so is the definition.

As in the previous edition, a(n) is defined by the rule of the entry's PARI program (by the author of
the sequence), which computed the data: a(0..6) = 1, 3, 9, 12, 24, 12, 24, and for n ≥ 7, a(n) is
a(n-2) plus an increment that depends on n mod 8. Every subtraction is from a larger number. So this
file settles the conjectures for the sequence computed by that program; it does not derive the
program from the geometric description.
-/

namespace OMA.S_oeis_a261957_c2

open PowerSeries

/-- A261957(n), following the entry's PARI program. -/
def a : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | 2 => 9
  | 3 => 12
  | 4 => 24
  | 5 => 12
  | 6 => 24
  | n + 7 =>
    if (n + 7) % 8 = 0 then a (n + 5) + 12
    else if (n + 7) % 8 = 1 then a (n + 5) + 15
    else if (n + 7) % 8 = 2 then a (n + 5) + 21
    else if (n + 7) % 8 = 3 then a (n + 5) + 12
    else if (n + 7) % 8 = 4 then a (n + 5) + 24
    else if (n + 7) % 8 = 5 then a (n + 5) - 9
    else if (n + 7) % 8 = 6 then a (n + 5) - 3
    else a (n + 5) + 6

/-- Barker's recurrence for n > 14, and his g.f. with the sign corrected. -/
theorem main :
    (∀ n : ℕ, 14 < n → (a n : ℤ) = a (n - 2) + a (n - 8) - a (n - 10)) ∧
    mk (fun n => (a n : ℤ)) * ((X - 1) ^ 2 * (X + 1) ^ 2 * (X ^ 2 + 1) * (X ^ 4 + 1)) =
      -(3 * X ^ 14 + 9 * X ^ 13 - 9 * X ^ 12 - 3 * X ^ 11 - 13 * X ^ 10 - 12 * X ^ 9 -
        11 * X ^ 8 - 6 * X ^ 7 - 15 * X ^ 4 - 9 * X ^ 3 - 8 * X ^ 2 - 3 * X - 1) := by
  sorry

end OMA.S_oeis_a261957_c2
