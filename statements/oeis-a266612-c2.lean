-- corrects: oeis-a266612
import Mathlib

/-!
# A266612: binary representation of the middle column of Rule 41

Source: https://oeis.org/A266612, "Conjectures from Colin Barker, Jan 02 2016 and Apr 17 2019":
  a(n) = (-9*(-1)^n+99991*2^(n-2)*5^(n-3)-11)/198 for n>2.
  a(n) = 10*a(n-1)+a(n-2)-10*a(n-3) for n>2.
  G.f.: (1-x^4+x^5) / ((1-x)*(1+x)*(1-10*x)).

Correction. The printed range of the recurrence contradicts the printed g.f., whose numerator
has degree 5; the g.f. gives the recurrence only for n > 5. With the range n > 2 it fails at
n = 4 (a(4) = 10100, the right side is 10101) and n = 5 (a(5) = 101001, the right side is 101000).
This edition states the recurrence for n > 5. The closed form, with its printed range,
and the g.f. are unchanged.

The automaton starts from one ON cell. Wolfram's numbering is used: the new value of a cell is
bit 4l + 2c + r of 41, where l, c, r are the old values of its left neighbour, itself and its
right neighbour. The rule acts on all of ℤ, so the background alternates (000 goes to ON and
111 to OFF). a(n) is the word of the middle cells of rows 0..n, row 0 first, read as decimal digits.
The first values are 1, 10, 101, 1010, 10100, 101001, 1010010. The closed form is stated in ℚ
and the recurrence in ℤ. The g.f. is stated after multiplying by its denominator, whose
constant term is 1.
-/

namespace OMA.S_oeis_a266612_c2

open PowerSeries

/-- The local rule, in Wolfram's numbering. -/
def rule (l c r : Bool) : Bool := Nat.testBit 41 (4 * l.toNat + 2 * c.toNat + r.toNat)

/-- Row `n` on the whole line, started from a single ON cell at position 0. -/
def row : ℕ → ℤ → Bool
  | 0, i => decide (i = 0)
  | n + 1, i => rule (row n (i - 1)) (row n i) (row n (i + 1))

/-- A266612(n): the middle cells of rows `0..n` read in base 10, row 0 most significant. -/
def a (n : ℕ) : ℕ := ∑ t ∈ Finset.range (n + 1), if row t 0 then 10 ^ (n - t) else 0

theorem main :
    (∀ n : ℕ, 2 < n → (a n : ℚ) = (-9 * (-1) ^ n + 99991 * 2 ^ (n - 2) * 5 ^ (n - 3) - 11) / 198) ∧
    (∀ n : ℕ, 5 < n → (a n : ℤ) = 10 * a (n - 1) + a (n - 2) - 10 * a (n - 3)) ∧
    PowerSeries.mk (fun n => (a n : ℤ)) * ((1 - X) * (1 + X) * (1 - 10 * X)) =
      1 - X ^ 4 + X ^ 5 := by
  sorry

end OMA.S_oeis_a266612_c2
