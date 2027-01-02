-- corrects: oeis-a253687
import Mathlib

/-!
# A253687: The total number of pentagons in a variant of pentagon expansion (side-to-side, two consecutive sides and one isolated side) after n iterations.

Source: https://oeis.org/A253687
Credit: @ivillar

Corrected edition of oeis-a253687. The recurrence is printed for n > 7, but it fails at n = 9
(the right side is 171, while a(9) = 167). Barker's own empirical g.f. in the same entry has a
numerator of degree 9 and so gives the recurrence exactly from n = 10 on. `main` states that
g.f. as printed, and the recurrence for n = 8 and every n > 9.

Conjecture (Colin Barker, Jan 09 2015), in the formula section of A253687:
a(n) = 2*a(n-1)-a(n-2)+a(n-4)-2*a(n-5)+a(n-6) for n>7.
Empirical g.f. (Colin Barker, Jan 09 2015):
x*(4*x^8-2*x^6-5*x^5-6*x^4-5*x^3-3*x^2-2*x-1) / ((x-1)^3*(x+1)*(x^2+1)).

The sequence is due to Kival Ngaokrajang (Jan 09 2015); offset 1, data 1, 4, 10, 21, 39, 64, 94,
129, 167, 212, 262, ...

Formalization notes:
* The terms of the entry were computed by its PARI program (by the author of the sequence), and
  `a` follows that program: an increment `d n` (2, 3, 5, 7 for n = 2, 3, 4, 5, and for n ≥ 6
  periodic in n mod 4: 5, 3, 7, 5 for n ≡ 0, 1, 2, 3), a running sum `b n = 1 + d 2 + ... + d n`
  (the program's variable a), and a(n) = b 1 + ... + b n (the program's variable p). This
  reproduces all 50 terms of the data (n = 1..50). `a 0 = 0` and `b 0 = 0` are placeholders for
  the term the entry does not have; the g.f. has constant term 0, in agreement with this.
* The recurrence is stated in `ℤ`. The g.f. is stated over `ℤ`, multiplied out by its
  denominator, which has constant term 1 up to sign, so nothing is lost.
-/

namespace OMA.S_oeis_a253687_c2

/-- The increment of the program at step n. -/
def d (n : ℕ) : ℕ :=
  if n < 3 then 2 else if n < 4 then 3 else if n < 5 then 5 else if n < 6 then 7
  else if n % 4 = 0 then 5 else if n % 4 = 1 then 3 else if n % 4 = 2 then 7 else 5

/-- The program's inner running sum (its variable `a`). -/
def b : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | n + 2 => b (n + 1) + d (n + 2)

/-- A253687(n): the program's outer running sum (its variable `p`). -/
def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => a n + b (n + 1)

open PowerSeries in
/-- Barker's g.f. as printed, and his recurrence with the corrected range. -/
theorem main :
    mk (fun n => (a n : ℤ)) * ((X - 1) ^ 3 * (X + 1) * (X ^ 2 + 1)) =
      X * (4 * X ^ 8 - 2 * X ^ 6 - 5 * X ^ 5 - 6 * X ^ 4 - 5 * X ^ 3 - 3 * X ^ 2 - 2 * X - 1) ∧
    ∀ n : ℕ, n = 8 ∨ 9 < n →
      (a n : ℤ) = 2 * a (n - 1) - a (n - 2) + a (n - 4) - 2 * a (n - 5) + a (n - 6) := by
  sorry

end OMA.S_oeis_a253687_c2
