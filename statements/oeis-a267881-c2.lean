-- corrects: oeis-a267881
import Mathlib

/-!
# A267881: ON cells of Rule 233 started from a single ON cell

Source: https://oeis.org/A267881, "Conjectures from Colin Barker, Jan 22 2016 and Apr 20 2019":
  a(n) = 2*a(n-1)-a(n-2) for n>2.
  G.f.: (1-2*x+4*x^2-x^5) / (1-x)^2.

Correction. The two printed lines contradict each other: the numerator of the g.f. has
degree 5, so the g.f. gives the recurrence only for n > 5. The printed range n > 2 fails
at n = 5, where a(5) = 11 while 2*9 - 6 = 12. This edition states
the recurrence for n > 5; the g.f. is unchanged.

Wolfram's numbering is used: the new value of a cell is bit 4l + 2c + r of 233, where l, c, r
are the old values of its left neighbour, itself and its right neighbour. The rule acts on
every cell of ℤ, so the OFF background changes too. a(n) counts the ON cells among the
cells -n..n of row n (row 0 is the start), as in the entry's program. The first values are
1, 0, 3, 6, 9, 11, 13. The g.f. is stated after multiplying by its denominator,
whose constant term is 1. The recurrence is stated in ℤ.
-/

namespace OMA.S_oeis_a267881_c2

open PowerSeries

/-- The local rule, in Wolfram's numbering. -/
def rule (l c r : Bool) : Bool := Nat.testBit 233 (4 * l.toNat + 2 * c.toNat + r.toNat)

/-- Row `n`, started from a single ON cell at position 0. -/
def row : ℕ → ℤ → Bool
  | 0, i => decide (i = 0)
  | n + 1, i => rule (row n (i - 1)) (row n i) (row n (i + 1))

/-- A267881(n): the number of ON cells among the cells `-n..n` of row `n`. -/
def a (n : ℕ) : ℕ := ∑ k ∈ Finset.range (2 * n + 1), if row n ((n : ℤ) - k) then 1 else 0

theorem main :
    (∀ n : ℕ, 5 < n → (a n : ℤ) = 2 * a (n - 1) - a (n - 2)) ∧
    PowerSeries.mk (fun n => (a n : ℤ)) * (1 - X) ^ 2 = 1 - 2 * X + 4 * X ^ 2 - X ^ 5 := by
  sorry

end OMA.S_oeis_a267881_c2
