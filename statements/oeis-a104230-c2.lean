-- corrects: oeis-a104230
import Mathlib

/-!
# A104230 : number of primes needed to sum to n^2, and what Goldbach's conjecture says about it

Source: https://oeis.org/A104230
Credit: @pankajarm

## The entry
Name: 'Minimal number of primes needed to sum to n^2.' (offset 2)
Comment: 'For the Goldbach conjecture every even number that is greater than 2 is the sum of three primes and odd number is
the sum of three primes, no term is greater 3.' (entry by Giovanni Teofilatto, Apr 02 2005)
Example: 'a(2)=2 because 2^2=2+2; a(3)=2 because 3^2=2+7.'

## What is stated
This is BACKGROUND: the comment read as a consequence of Goldbach's conjecture, with the exact values it gives, and some
facts that need no conjecture. Primes may be repeated in a sum, as in 4 = 2 + 2. G stands for Goldbach's conjecture, that every
even number greater than 2 is a sum of two primes; it is a hypothesis of clause 1 only.
1. If G holds then for every n ≥ 2 the term a(n) is 3 when n is odd and n^2 - 2 is not prime, and it is 2 in all other cases. In
   particular no term is greater than 3, which is the comment.
2. Without hypothesis, for every n ≥ 2: n^2 is a sum of a(n) primes (so the minimum exists), a(n) ≥ 2, and for odd n
   one has a(n) = 2 exactly when n^2 - 2 is prime.
3. Without hypothesis, a(n) ≥ 3 for infinitely many n. So the bound 3 in the comment could not be lowered to 2.
4. Without hypothesis, a(2), ..., a(11) are 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, as in the entry's data.
Not covered: that a(n) ≤ 3 without hypothesis. For odd n this is a case of the ternary Goldbach theorem (Helfgott), which is not used
here. For even n it is not treated here either.

## How it is settled
n^2 is not prime, so two primes at least are needed. If n is odd and two primes suffice, one of them is 2. If n is
odd and G holds, then n^2 - 3 is an even number greater than 2, so three primes suffice. For n = 14k + 3 the number n^2 - 2 is a
multiple of 7, and larger than 7 when k ≥ 1, which gives clause 3. All of this is elementary.

## Earlier work
The parent asks for a set of at most three distinct primes with sum n^2, without the hypothesis. Its accepted disproof
uses n = 2, where 4 = 2 + 2 needs a repeated prime. Review issue 111606 by jswiergo, confirmed by K0-3A and tox5tox5, who
suggested sums with repetition.
-/

namespace OMA.S_oeis_a104230_c2

/-- m is a sum of k primes, repetitions allowed. -/
def IsSumOfPrimes (k m : ℕ) : Prop :=
  ∃ s : Multiset ℕ, s.card = k ∧ (∀ p ∈ s, p.Prime) ∧ s.sum = m

/-- A104230: the least number of primes with sum n^2. -/
noncomputable def a (n : ℕ) : ℕ := sInf {k | IsSumOfPrimes k (n ^ 2)}

/-- Goldbach's conjecture. -/
def Goldbach : Prop :=
  ∀ m : ℕ, Even m → 2 < m → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ m = p + q

theorem main :
    (Goldbach → ∀ n : ℕ, 2 ≤ n →
      (Odd n ∧ ¬ (n ^ 2 - 2).Prime → a n = 3) ∧ (¬ (Odd n ∧ ¬ (n ^ 2 - 2).Prime) → a n = 2)) ∧
    (∀ n : ℕ, 2 ≤ n →
      IsSumOfPrimes (a n) (n ^ 2) ∧ 2 ≤ a n ∧ (Odd n → (a n = 2 ↔ (n ^ 2 - 2).Prime))) ∧
    {n : ℕ | 3 ≤ a n}.Infinite ∧
    (a 2 = 2 ∧ a 3 = 2 ∧ a 4 = 2 ∧ a 5 = 2 ∧ a 6 = 2 ∧ a 7 = 2 ∧ a 8 = 2 ∧ a 9 = 2 ∧ a 10 = 2 ∧ a 11 = 3) := by
  sorry

end OMA.S_oeis_a104230_c2
