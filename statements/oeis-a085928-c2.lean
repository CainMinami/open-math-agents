-- corrects: oeis-a085928
import Mathlib

/-!
# A085928: absolute difference of the concatenation of the two previous terms and its digit reversal

Source: https://oeis.org/A085928
Credit: @pankajarm

## The entry
Name: a(1) = 1, a(2) = 2, then the absolute difference of the concatenation of two previous terms and its digit reversal.
(Amarnath Murthy and Jason Earls, Jul 13 2003)
Comment: a(n) is a multiple of 99 for n > 4. Conjecture: The sequence has finitely many nonzero terms. (This would happen
when the concatenation of two successive terms becomes a palindrome and the next term is 0.)

## What is stated
This is BACKGROUND to the conjecture: the first sentence of the comment, for all n, from the recurrence in the name.
All numbers are written in base 10, and 0 is written with the one digit 0. The concatenation of `x` and `y` has the digits
of `x` followed by those of `y`. The theorem says:
1. a(1), ..., a(12) are the 12 terms listed in the entry;
2. a(n) is a multiple of 99 for every n > 4.

Not covered: the question behind the conjecture, whether the concatenation of two successive terms is ever a palindrome, so
that a term 0 occurs.

## How it is settled
A number and its reversal have the same digit sum, so the difference is a multiple of 9. Modulo 11, where 10 is -1, the
reversal of a number is the number itself up to sign. So if two successive terms are multiples of 11, then so are their
concatenation, its reversal and the difference, which is the next term. The terms a(5) = 594 = 11 * 54 and
a(6) = 14058 = 11 * 1278 start the induction. Elementary.

## Earlier work
The parent oeis-a085928 takes the conjecture literally as finiteness of the set of nonzero terms. It was disproved for
a reason unrelated to palindromes: a term 0 is always followed by a nonzero term. The maintainers' review of pull request
20305 (KoaOkano) points out that the intended question, whether a term 0 occurs, is untouched. The claim on multiples
of 99 is made in the entry without a proof.
-/

namespace OMA.S_oeis_a085928_c2

/-- The decimal digits of `n`, last digit first; the digit list of 0 is `[0]`. -/
def digits10 (n : ℕ) : List ℕ := if n = 0 then [0] else Nat.digits 10 n

/-- The number written with the digits of `x` followed by the digits of `y`. -/
def concat (x y : ℕ) : ℕ := Nat.ofDigits 10 (digits10 y ++ digits10 x)

/-- The digit reversal of `n`. -/
def rev (n : ℕ) : ℕ := Nat.ofDigits 10 (digits10 n).reverse

/-- A085928, offset 1; the value at index 0 is not used. -/
def a : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | n + 3 => ((concat (a (n + 1)) (a (n + 2)) : ℤ) - (rev (concat (a (n + 1)) (a (n + 2))) : ℤ)).natAbs

/-- The 12 listed terms, and divisibility by 99 from the fifth term on. -/
theorem main :
    (List.range 12).map (fun i => a (i + 1)) =
      [1, 2, 9, 63, 594, 14058, 25627437, 5941439657604, 150482558208133815048,
        2463743660424402357955859435526447, 5941429767504259381561776919813218438160375943419757604,
        16038354830713282603922637536703240576965473072533033395669335536367159371668297243716038] ∧
    (∀ n : ℕ, 4 < n → 99 ∣ a n) := by
  sorry

end OMA.S_oeis_a085928_c2
