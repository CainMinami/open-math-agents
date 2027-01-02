-- corrects: oeis-a110278
import Mathlib

/-!
# A110278 : n such that the perfect deficiencies of n and n + 1 are both squares; powers of 2, primes and Fermat primes

Source: https://oeis.org/A110278
Credit: @pankajarm

## The entry
Name: Values of n such that the perfect deficiency (A109883) of n and n+1 are both squares. Data 1, 4, 5, 16, 37, 256,
65536, 80656, ... Comment: Conjecture: sequence is infinite. (Entry by Jason Earls, Jul 18 2005.)
The perfect deficiency A109883(n): start subtracting from n its divisors beginning from 1 until one reaches a number
smaller than the last divisor subtracted or reaches the last nontrivial divisor < n. The program of Michel Marcus in
A110278 goes through the divisors d of n in increasing order with r = n at first, returns r as soon as r < d, and
replaces r by r - d otherwise; it returns 0 if the divisors run out. This program is what is formalised.

## What is stated
This is a PARTIAL result, and as to the conjecture a conditional one: the sequence is infinite if there are infinitely
many Fermat primes. The other clauses are unconditional. Write D(n) for the perfect deficiency.
1. If n >= 2 and the sum of all divisors of n is at most 2n, then D(n) is 2n minus that sum. In particular D(p) = p - 1 for
   each prime p and D(2^m) = 1 for each m >= 1. (By the program D(1) = 0, as in the data of A109883.)
2. If n is prime, then n is a term exactly when n - 1 and D(n + 1) are squares. If n + 1 is prime, then n is a term
   exactly when n and D(n) are squares.
3. For m >= 1, 2^m is a term exactly when D(2^m + 1) is a square. For k >= 1, if the Fermat number 2^(2^k) + 1 is
   prime, then 2^(2^k) is a term.
4. If infinitely many Fermat numbers are prime, then the sequence is infinite.
5. The terms up to 300 are 1, 4, 5, 16, 37, 256, as in the data.
Not covered: the conjecture itself. The hypothesis in 4 is an open question, and it is widely expected to be false (only
five Fermat primes are known), so 4 explains the terms 4, 16, 256, 65536 but is no evidence for the conjecture.

## How it is settled
For n >= 2, if the divisors below n have sum at most n, the subtraction never stops early and leaves n minus that sum, which is
smaller than n. The rest follows by inserting primes and powers of 2, and part 5 is a computation. Elementary; the
argument is our own.

## Earlier work
The parent statement subtracted the divisors in decreasing order and skipped those that did not fit. That is a different
function, with more terms (17, 36, 100, ...), for which infinitude was then proved. This was reported in review issue
175862 (Tachy) and confirmed by CydeWeys and jswiergo.
-/

namespace OMA.S_oeis_a110278_c2

/-- The divisors of n in increasing order, from 1 to n. -/
def divisorList (n : ℕ) : List ℕ := (List.range (n + 1)).filter fun d => 0 < d ∧ d ∣ n

/-- Subtract the listed numbers from r one after the other; stop with r as soon as the next one is larger than r. -/
def subtractAll : ℕ → List ℕ → ℕ
  | _, [] => 0
  | r, d :: ds => if r < d then r else subtractAll (r - d) ds

/-- A109883: the perfect deficiency of n. -/
def D (n : ℕ) : ℕ := subtractAll n (divisorList n)

/-- A110278: n >= 1 such that the perfect deficiencies of n and n + 1 are both squares. -/
def IsTerm (n : ℕ) : Prop := 1 ≤ n ∧ IsSquare (D n) ∧ IsSquare (D (n + 1))

theorem main :
    ((∀ n : ℕ, 2 ≤ n → ∑ d ∈ n.divisors, d ≤ 2 * n → D n + ∑ d ∈ n.divisors, d = 2 * n) ∧
      (∀ p : ℕ, p.Prime → D p = p - 1) ∧ (∀ m : ℕ, 1 ≤ m → D (2 ^ m) = 1)) ∧
    ((∀ n : ℕ, n.Prime → (IsTerm n ↔ IsSquare (n - 1) ∧ IsSquare (D (n + 1)))) ∧
      (∀ n : ℕ, (n + 1).Prime → (IsTerm n ↔ IsSquare n ∧ IsSquare (D n)))) ∧
    ((∀ m : ℕ, 1 ≤ m → (IsTerm (2 ^ m) ↔ IsSquare (D (2 ^ m + 1)))) ∧
      (∀ k : ℕ, 1 ≤ k → (2 ^ 2 ^ k + 1).Prime → IsTerm (2 ^ 2 ^ k))) ∧
    ({k : ℕ | (2 ^ 2 ^ k + 1).Prime}.Infinite → {n : ℕ | IsTerm n}.Infinite) ∧
    (∀ n : ℕ, n ≤ 300 → (IsTerm n ↔ n ∈ ({1, 4, 5, 16, 37, 256} : Finset ℕ))) := by
  sorry

end OMA.S_oeis_a110278_c2
