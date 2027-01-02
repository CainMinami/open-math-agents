-- corrects: oeis-a109864
import Mathlib

/-!
# A109864 : least palindromic prime beginning with n, and when there is none

Source: https://oeis.org/A109864
Credit: @pankajarm

## The entry
Name: 'Least palindromic prime beginning with n, or 0 if no such prime exists.' (offset 1)
Comment: 'Conjecture: a(n) = 0 if and only if n > 3 and n begins with 2,4,6,8 or 5 (most significant
digit).' The entry is by Amarnath Murthy, Jul 08 2005; its data have a(5) = 5, so `n = 5` is an evident
oversight in the comment: the intended exceptions are the primes 2 and 5 themselves.

## What is stated
This is a PARTIAL result: one direction of the conjecture, with the exception `n = 5` supplied, for
all `n`. A number is a palindrome if its list of decimal digits equals its reverse, and `m` begins
with `n` if the decimal digits of `n`, most significant first, are an initial segment of those of `m`.
`main` says
1. if `n ≥ 1` begins with 2, 4, 5, 6 or 8 and is neither 2 nor 5, then `a n = 0`;
2. `a n ≠ 0` exactly when some palindromic prime begins with `n` (so the value 0 is never
   ambiguous);
3. if `a n` is neither 0 nor 11, then `a n` has an odd number of digits (not in the entry);
4. the values `a 1 = 11`, `a 2 = 2`, `a 3 = 3`, `a 5 = 5`, `a 7 = 7`, `a 9 = 919`, `a 10 = 101` of the data.

Not covered: the other direction, that every `n` beginning with 1, 3, 7 or 9 is the beginning of some
palindromic prime. That is the hard part of the conjecture and stays open here.

## How it is settled
The last digit of a palindrome is its first one. So a palindromic prime that begins with such an `n` ends in
2, 4, 5, 6 or 8 and hence is 2 or 5, and then `n` is 2 or 5. For 3, a palindrome with an even
number of digits is divisible by 11. All of this is elementary.

## Earlier work
The parent states the comment word for word, so it fails at `n = 5`, and it was refuted in that
way (pull request 21153 by agchua; the same remark was made earlier in the repository
thatnealpatel/proofs, file A109864Refutation.lean). That says nothing about the rest of the conjecture.
-/

namespace OMA.S_oeis_a109864_c2

/-- `m` is a palindrome in base 10. -/
def IsPal (m : ℕ) : Prop := (Nat.digits 10 m).reverse = Nat.digits 10 m

/-- The decimal representation of `m` begins with the decimal representation of `n`. -/
def BeginsWith (n m : ℕ) : Prop := (Nat.digits 10 n).reverse <+: (Nat.digits 10 m).reverse

/-- The least palindromic prime beginning with `n`, or 0 if there is none (the infimum of the empty
set of natural numbers is 0). -/
noncomputable def a (n : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ IsPal p ∧ BeginsWith n p}

/-- No palindromic prime begins with `n` when `n` starts with 2, 4, 5, 6 or 8, except for 2 and 5;
meaning of the value 0; parity of the number of digits; and values. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → n ≠ 2 → n ≠ 5 →
      (BeginsWith 2 n ∨ BeginsWith 4 n ∨ BeginsWith 5 n ∨ BeginsWith 6 n ∨ BeginsWith 8 n) →
      a n = 0) ∧
    (∀ n : ℕ, a n ≠ 0 ↔ ∃ p : ℕ, p.Prime ∧ IsPal p ∧ BeginsWith n p) ∧
    (∀ n : ℕ, a n ≠ 0 → a n ≠ 11 → Odd (Nat.digits 10 (a n)).length) ∧
    (a 1 = 11 ∧ a 2 = 2 ∧ a 3 = 3 ∧ a 5 = 5 ∧ a 7 = 7 ∧ a 9 = 919 ∧ a 10 = 101) := by
  sorry

end OMA.S_oeis_a109864_c2
