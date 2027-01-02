-- corrects: oeis-a059799
import Mathlib

/-!
# A059799 : primes p with p + reversal(p) a square, and necessary conditions for a prime rare number

Source: https://oeis.org/A059799
Credit: @pankajarm

## The entry
Name: 'Primes which when added to their reversals are squares.' (offset 1; data 2, 29, 47, 83, 263, 461, 20147, ...)
Comment: 'Idea from Carlos Rivera's The Prime Puzzles and Problems Connection, Conjecture 23.'
That page (https://www.primepuzzles.net/conjectures/conj_023.htm) is about Shyam Sunder Gupta's rare numbers: numbers that are
not palindromes and whose sum with, and difference from, their decimal reversal are both squares, such as 65. As review
issue 171292 recalls, the question there is whether a prime can be a rare number; Gupta conjectures that it cannot.

## What is stated
This is a PARTIAL result towards that question, together with BACKGROUND on the sequence itself. The question stays open.
1. Every term p of the sequence satisfies p = 2 mod 3; if p has an even number of decimal digits then 121 divides
   p + reversal(p); and the only palindrome in the sequence is 2.
2. Suppose p is a prime, not a palindrome, and both p + reversal(p) and |p - reversal(p)| are squares. Then
   reversal(p) < p; p = 5 mod 12; 4 divides reversal(p); the first decimal digit of p is 8 (written as
   8 * 10^k ≤ p < 9 * 10^k for some k) and its last digit is 3 or 7; if the number of digits is odd then 1089 divides
   p - reversal(p), and if it is even then 121 divides p + reversal(p).
3. The terms of the sequence below 1000 are exactly 2, 29, 47, 83, 263, 461, as in the data.
Not covered: whether a prime rare number exists, and whether the sequence of the entry is infinite.

## How it is settled
Modulo 99 the reversal of an m-digit number n is 10^(m-1) * n, because 100 = 1 mod 99; this gives the facts modulo 3, 11
and 33. If p + r = x^2 and r - p = y^2 then 2p = (x - y)(x + y) with both factors even, so p = 2; hence r < p. Then
x^2 + y^2 = 2p forces x and y odd, so p = 1 mod 4 and 4 divides r. Since r < p, the last digit of p is at most its first
digit, which is even; comparing with the last digits of squares leaves only 8 and 3 or 7.

## Earlier work
The parent statement says only that there is exactly one set with the membership rule of the entry, which holds for any rule.
Review issue 171292 by Air-crypto, confirmed by jswiergo and CydeWeys. Gupta conjectured that no
rare number is prime, and Rivera's page asks for a proof or disproof. Most of part 2 is Gupta's: the page lists, for all rare
numbers, that a last digit 3 or 7 forces first digit 8, that 1 and 9 cannot be last digits, and the divisibility by 121 or
1089 according to the parity of the number of digits; its digital roots give the condition mod 3. The condition p = 1 mod 4
(hence 5 mod 12), 4 | reversal(p), and the exclusion of reversal(p) > p are worked out here; they are elementary and
probably known. The new point is a machine-checked proof of all of them together for primes.
-/

namespace OMA.S_oeis_a059799_c2

/-- The decimal reversal of n. Leading zeros that arise are dropped, so 560 has reversal 65. -/
def rev (n : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 n).reverse

/-- The terms of A059799: primes p such that p plus its reversal is a square. -/
def IsTerm (p : ℕ) : Prop := p.Prime ∧ IsSquare (p + rev p)

/-- The number of decimal digits of n, for n > 0. -/
def numDigits (n : ℕ) : ℕ := (Nat.digits 10 n).length

theorem main :
    (∀ p : ℕ, IsTerm p →
      p % 3 = 2 ∧ (Even (numDigits p) → 121 ∣ p + rev p) ∧ (rev p = p → p = 2)) ∧
    (∀ p : ℕ, p.Prime → rev p ≠ p → IsSquare (p + rev p) → IsSquare |(p : ℤ) - (rev p : ℤ)| →
      rev p < p ∧ p % 12 = 5 ∧ 4 ∣ rev p ∧
      (∃ k : ℕ, 8 * 10 ^ k ≤ p ∧ p < 9 * 10 ^ k) ∧ (p % 10 = 3 ∨ p % 10 = 7) ∧
      (Odd (numDigits p) → 1089 ∣ p - rev p) ∧ (Even (numDigits p) → 121 ∣ p + rev p)) ∧
    (∀ p : ℕ, p < 1000 → (IsTerm p ↔ p ∈ ({2, 29, 47, 83, 263, 461} : Finset ℕ))) := by
  sorry

end OMA.S_oeis_a059799_c2
