-- corrects: oeis-a078132
import Mathlib

/-!
# A078132 : the primes that are sums of cubes greater than 1, determined completely

Source: https://oeis.org/A078132
Credit: @pankajarm

## The entry
Name: Primes which can be written as sum of cubes > 1. Data 43, 59, 67, 83, 89, 97, ...
Comment (Jonathan Vos Post, Sep 21 2006): Equivalent to primes which can be written as the sum of cubes of primes; the
question being what is the minimum number of terms in such sums when they can be written in more than one way?
Comment (Jonathan Vos Post, Sep 21 2006), quoting Mikawa and Peneva: One of the famous and still unsettled problems in
additive prime number theory is the conjecture that every sufficiently large integer satisfying some natural
congruence conditions, can be written as the sum of four cubes of primes.

## What is stated
This is BACKGROUND on the sequence itself, together with necessary congruences for the quoted conjecture, which is not
settled. Cubes may be repeated in a sum, as in the example 97 = 27 + 27 + 27 + 8 + 8 of the entry.
1. The equivalence in the first comment holds for every integer n, prime or not: n is a sum of one or more cubes > 1
   exactly when it is a sum of one or more cubes of primes.
2. A prime p is in the sequence exactly when it is not one of the 23 primes 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
   41, 47, 53, 61, 71, 73, 79, 101, 103, 109, 127. So all primes from 131 on are terms.
3. If n is a sum of four cubes of primes greater than 7, then n is even, n mod 9 is one of 0, 2, 4, 5, 7, and n mod 7 is
   one of 0, 2, 3, 4, 5. So mod 7 conditions have to be among the natural congruence conditions of the quoted conjecture
   when the primes are larger than 7.
Not covered: the conjecture on four cubes of primes (the conditions in 3 are necessary; nothing is said on whether they
are sufficient), the results of Hua, and the question on the least number of terms.

## How it is settled
For 1, if p is a prime factor of x and x = p k, then the cube of x is the sum of k^3 copies of the cube of p. For 2, every
integer above 181 has the form 8a + 27b with a, b >= 0, and below 216 only the cubes 8, 27, 64, 125 can occur. For 3,
the cube of a prime above 7 is odd and is 1 or -1 mod 9 and mod 7. All of this is elementary.

## Earlier work
The parent statement formalised the quoted conjecture with parity and a condition mod 9 only, and it was refuted by an
obstruction mod 7 and mod 13. This was reported in review issue 175335 (Tachy) and confirmed by jswiergo and jwiedeman,
who point out the missing mod 7 condition.
-/

namespace OMA.S_oeis_a078132_c2

/-- n is a sum of one or more cubes of integers greater than 1, repetition allowed. -/
def IsSumOfCubes (n : ℕ) : Prop :=
  ∃ l : List ℕ, l ≠ [] ∧ (∀ x ∈ l, 1 < x) ∧ (l.map (· ^ 3)).sum = n

/-- n is a sum of one or more cubes of primes, repetition allowed. -/
def IsSumOfPrimeCubes (n : ℕ) : Prop :=
  ∃ l : List ℕ, l ≠ [] ∧ (∀ x ∈ l, x.Prime) ∧ (l.map (· ^ 3)).sum = n

/-- A078132: the primes that are sums of cubes greater than 1. -/
def IsTerm (p : ℕ) : Prop := p.Prime ∧ IsSumOfCubes p

theorem main :
    (∀ n : ℕ, IsSumOfCubes n ↔ IsSumOfPrimeCubes n) ∧
    (∀ p : ℕ, p.Prime → (IsTerm p ↔
      p ∉ ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47, 53, 61, 71, 73, 79, 101, 103, 109, 127} :
        Finset ℕ))) ∧
    (∀ p q r s : ℕ, p.Prime → q.Prime → r.Prime → s.Prime → 7 < p → 7 < q → 7 < r → 7 < s →
      Even (p ^ 3 + q ^ 3 + r ^ 3 + s ^ 3) ∧
      (p ^ 3 + q ^ 3 + r ^ 3 + s ^ 3) % 9 ∈ ({0, 2, 4, 5, 7} : Finset ℕ) ∧
      (p ^ 3 + q ^ 3 + r ^ 3 + s ^ 3) % 7 ∈ ({0, 2, 3, 4, 5} : Finset ℕ)) := by
  sorry

end OMA.S_oeis_a078132_c2
