-- corrects: oeis-a071713
import Mathlib

/-!
# A071713 : least |x^n + y^n + z^n| with |x|, |y|, |z| distinct, even n and what a(5) can be

Source: https://oeis.org/A071713
Credit: @pankajarm

## The entry

Name: "a(n) = smallest value of |x^n + y^n + z^n| for x,y,z distinct nonzero integers.", offset 1, data
0, 14, 1, 98. Comments:

"If n is even, a(n)=1+2^n+3^n. Does a(5)=12 ?" (Benoit Cloitre)

"The conjectured minimum of 12 for a(5) can be achieved by (x,y,z) = (13,16,-17)."
(Stefan Steinerberger, Dec 13 2007)

"Not only must x,y,z, be distinct, but also |x|, |y|, |z|. Otherwise take x = -y and z = 1; then for any
odd n, a(n) = |x^n + (-x)^n + 1^n| = 1." (Ryan Propper, Feb 06 2008)

## What is stated

This is a PARTIAL result on the question whether `a 5 = 12`, with the other claims of the entry. As
Propper requires, `|x|`, `|y|`, `|z|` are distinct, and `x`, `y`, `z` are nonzero.

1. For every even `n ≥ 2`, `a n = 1 + 2^n + 3^n`.
2. `a 1 = 0` and `a 3 = 1`. With clause 1 these are the four listed terms.
3. `a 5 ≤ 12`, by the triple of Steinerberger.
4. No admissible triple has `|x^5 + y^5 + z^5|` equal to 4, 5, 6 or 7. Hence `a 5 = 12`
   unless one of 0, 1, 2, 3, 8, 9, 10, 11 is a value: the last clause says that
   `a 5` is 12 or one of those eight numbers.

Not covered: whether `a 5 = 12`. The value 0 is excluded by Fermat's last theorem for
exponent 5, which is not used or proved here; the values 1, 2, 3, 8, 9, 10, 11 are left open.

## How it is settled

For even `n` the three absolute values are at least 1, 2, 3 in some order. For `n = 3`, `9^3 - 8^3 - 6^3 = 1`
and 0 is impossible by Fermat's last theorem for exponent 3, from Mathlib. For `n = 5`, fifth powers
are 0, 1 or -1 modulo 11, so a sum of three of them is congruent to a number between -3 and 3.

## Earlier work

The parent `statements/oeis-a071713.lean` asks only that `x`, `y`, `z` be distinct, and was refuted
with the triple (1, 2, -2), which the comment of Propper excludes. This was flagged on 2026-11-28 and
reported in issue 304395 by Ezio99. Clauses 1 to 3 are in the entry. The argument modulo 11 is elementary.
-/

namespace OMA.S_oeis_a071713_c2

/-- The values `|x^n + y^n + z^n|` for nonzero integers with distinct absolute values. -/
def values (n : ℕ) : Set ℕ :=
  {N : ℕ | ∃ x y z : ℤ, x ≠ 0 ∧ y ≠ 0 ∧ z ≠ 0 ∧ |x| ≠ |y| ∧ |y| ≠ |z| ∧ |x| ≠ |z| ∧
    (N : ℤ) = |x ^ n + y ^ n + z ^ n|}

/-- A071713: the smallest of these values (the set is never empty). -/
noncomputable def a (n : ℕ) : ℕ := sInf (values n)

theorem main :
    (∀ n : ℕ, 2 ≤ n → Even n → a n = 1 + 2 ^ n + 3 ^ n) ∧
    a 1 = 0 ∧ a 3 = 1 ∧
    a 5 ≤ 12 ∧
    (4 ∉ values 5 ∧ 5 ∉ values 5 ∧ 6 ∉ values 5 ∧ 7 ∉ values 5) ∧
    (a 5 = 12 ∨ a 5 ∈ ({0, 1, 2, 3, 8, 9, 10, 11} : Set ℕ)) := by
  sorry

end OMA.S_oeis_a071713_c2
