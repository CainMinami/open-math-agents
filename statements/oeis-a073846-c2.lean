-- corrects: oeis-a073846
import Mathlib

/-!
# A073846: a permutation of the positive integers whose only fixed points are 1, 2 and 9

Source: https://oeis.org/A073846
Credit: @pankajarm

## The entry

Name: a(1) = 1; thereafter, every even-indexed term is prime and every odd-indexed term is composite.
Offset 1, data 1, 2, 4, 3, 6, 5, 8, 7, 9, 11, 10, 13, 12, 17, ... From the comment of Chayim Lowen, Aug 12 2015:

> Consider f(n,k) = a(f(n,k-1)) with f(n,0) = n. Let us also define f(n,k) for negative values of k as well using:
> f(n,k-1) = A073898(f(n,k)) where A073898(a(n)) = a(A073898(n)) = n. [...] These sequences can only behave in one of two ways.
> They can either be periodic with f(n,m) = f(n,0) for some m, or they can include infinitely many distinct values. Here is
> the behavior of R#(n) for n<=100: R#(1), R#(2) and R#(9) are 1-cycles. [...]

## What is stated

This is BACKGROUND: claims that the comment makes or uses, proved for all n. The primes and the composite numbers are each taken in
increasing order, as the data shows: a(2), a(4), ... are the primes and a(3), a(5), ... the composites. `main` says

1. the first 13 terms are those of the data (a check of the definition);
2. a is a bijection of the positive integers onto themselves, so the inverse A073898 used in the comment exists;
3. for every n at least 1, either f(n,m) = n for some m at least 1, or the values f(n,0), f(n,1), f(n,2), ... are pairwise
   distinct, which is the alternative of the comment for k at least 0;
4. a(n) = n with n at least 1 only for n = 1, 2 and 9. The comment records these 1-cycles for n up to 100; here it is proved that there
   are no others.

Not covered: the open part of the comment, that the orbits of 34, 42, 50, 60, 74, 82, 86, 88 and 98 are infinite; the longer
cycles listed there; the list of Michel Marcus of all integers that lie in cycles; the asymptotic formula of Thomas Ordowski.

## How it is settled

Every positive integer is 1, a prime or a composite, and the primes and the composites are infinite in number, which gives clause 2.
Clause 3 holds for every injective map. For clause 4, an even n with a(n) = n is an even prime. An odd n = 2 m + 3 with a(n) = n is
composite, and exactly m composites are smaller than n. But among the numbers below 11 there are 5 composites, and each further pair of
consecutive numbers contains an even one, so for m at least 4 there are more than m composites below 2 m + 3. This leaves n = 9.

## Earlier work

The parent statement defines the sequence by Zumkeller's formula and then states this formula. The maintainers flagged it
as a tautology, as did CydeWeys in review issue 199909 (confirmed by mradon1337 and eltociear); eltociear also noted that the parent's first nonprime
is 0 and not 1. The results here are elementary.
-/

namespace OMA.S_oeis_a073846_c2

/-- A composite number. -/
def Composite (k : ℕ) : Prop := 1 < k ∧ ¬ k.Prime

/-- A073846: a(1) = 1, and for larger n the next prime in order if n is even, the next composite in order if n is odd.
The value at 0 is not part of the sequence. -/
noncomputable def a (n : ℕ) : ℕ :=
  if n = 0 then 0
  else if n = 1 then 1
  else if n % 2 = 0 then Nat.nth Nat.Prime (n / 2 - 1)
  else Nat.nth Composite ((n - 3) / 2)

theorem main :
    (List.range 13).map (fun i => a (i + 1)) = [1, 2, 4, 3, 6, 5, 8, 7, 9, 11, 10, 13, 12] ∧
    Set.BijOn a {n | 1 ≤ n} {n | 1 ≤ n} ∧
    (∀ n : ℕ, 1 ≤ n → (∃ m : ℕ, 1 ≤ m ∧ a^[m] n = n) ∨ Function.Injective (fun k : ℕ => a^[k] n)) ∧
    (∀ n : ℕ, 1 ≤ n → (a n = n ↔ n = 1 ∨ n = 2 ∨ n = 9)) := by
  sorry

end OMA.S_oeis_a073846_c2
