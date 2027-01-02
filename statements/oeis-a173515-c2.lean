-- corrects: oeis-a173515
import Mathlib

/-!
# A173515 : Fermat near misses x^3 + y^3 = z^3 - n, the excluded and the attained n, and the least z

Source: https://oeis.org/A173515
Credit: @pankajarm

## The entry
Name: 'Consider positive integer solutions to x^3 + y^3 = z^3 - n or 'Fermat near misses' of 1, 2, 3 ... Arrange known
solutions by increasing values of n. Sequence gives value of lowest z for a given n.' (data 9, 7, 2, 812918, 18, 217, 4, 3, ...,
belonging to n = 1, 2, 6, 7, 8, 9, 10, 11, ...)
Comment: 'There is no solution for any n congruent to 4 or 5 mod 9.'
Comment: 'Per the Elsenhans and Jahnel link there are no solutions found for 3, 33, 39 and 42 in the 0-to-50 range, with a
search bound of 10^14.' Example: 'It is unknown if there is a solution when n = 3.'

## What is stated
This is BACKGROUND on the solutions and the least z. Here x, y, z and n are positive.
1. There is no solution for n congruent to 4 or 5 mod 9.
2. There is a solution for n = 3 and one for n = 33. So the remark in the example section is out of date. The numbers were
   found by Booker and Sutherland (3) and by Booker (33); here they are only checked.
3. The least z is 9, 7, 2, 18, 4, 3 for n = 1, 2, 6, 8, 10, 11, as in the data.
4. For every t ≥ 1 there are solutions for n = t^3 with z = 9t and for n = 2t^3 with z = 7t.
5. Whenever there is a solution for n, its z satisfies z^3 ≥ n + 2; and for every c ≥ 2 the least z for n = c^3 - 2 is c.
Not covered: the author's conjecture that no explicit formula or recurrence exists, which is not a precise statement; whether
the z found for 3 and 33 are least; the data for n = 7, 9 and n ≥ 12; and whether solutions exist for n = 39 and n = 42.

## How it is settled
1: cubes are 0, 1 or 8 mod 9. 2: exact arithmetic. 3: a finite search below the given z. 4: scale 6^3 + 8^3 + 1 = 9^3 and
5^3 + 6^3 + 2 = 7^3. 5: x^3 + y^3 is at least 2, with equality for x = y = 1.

## Earlier work
The parent statement says only that solutions exist for arbitrarily large n. Review issue 236867 by CydeWeys, confirmed by
ckpxgfnksd-max, jswiergo and eltociear. The observation that the published solutions for 3 and 33 have the signs required
here, and that those for 39 and 42 do not, is in the comment of ckpxgfnksd-max. All of this is elementary or known.
-/

namespace OMA.S_oeis_a173515_c2

/-- x^3 + y^3 = z^3 - n has a solution in positive integers x, y with this n and z. -/
def Solves (n z : ℕ) : Prop := ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x ^ 3 + y ^ 3 + n = z ^ 3

/-- z is the lowest z for the given n. -/
def IsLowest (n z : ℕ) : Prop := IsLeast {w : ℕ | Solves n w} z

theorem main :
    (∀ n : ℕ, n % 9 = 4 ∨ n % 9 = 5 → ∀ z : ℕ, ¬ Solves n z) ∧
    (Solves 3 569936821221962380720 ∧ Solves 33 8866128975287528) ∧
    (IsLowest 1 9 ∧ IsLowest 2 7 ∧ IsLowest 6 2 ∧ IsLowest 8 18 ∧ IsLowest 10 4 ∧ IsLowest 11 3) ∧
    (∀ t : ℕ, 1 ≤ t → Solves (t ^ 3) (9 * t) ∧ Solves (2 * t ^ 3) (7 * t)) ∧
    ((∀ n z : ℕ, 0 < n → Solves n z → n + 2 ≤ z ^ 3) ∧ ∀ c : ℕ, 2 ≤ c → IsLowest (c ^ 3 - 2) c) := by
  sorry

end OMA.S_oeis_a173515_c2
