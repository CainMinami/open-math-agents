-- corrects: oeis-a101083
import Mathlib

/-!
# A101083 : the weak form of Grimm's conjecture for short intervals, and a logarithmic lower bound for a(n)

Source: https://oeis.org/A101083
Credit: @pankajarm

## The entry
Name: 'Largest k such that the product (n+1)(n+2)...(n+k) has at least k distinct prime factors.' (offset 1; data 2, 3, 4,
4, 3, 5, 4, 6, 6, 7, ...)
Comment (T. D. Noe, 2004): 'This sequence is based on a slightly weaker, but still unproved, version of Grimm's conjecture: If
there is no prime in the interval [n+1, n+k], then the product (n+1)(n+2)...(n+k) has at least k distinct prime divisors.'

## What is stated
This is a PARTIAL result towards the weak Grimm conjecture quoted above, always for n ≥ 1 as in the entry (offset 1).
1. If k ≥ 1 and n is at least the least common multiple of 1, ..., k-1, then (n+1)...(n+k) has at least k distinct prime
   factors. Here no assumption on primes in the interval is needed.
2. The weak Grimm conjecture holds for every n ≥ 1 and every interval length k ≤ 9.
3. For every n ≥ 1 the largest k of the name exists, and it satisfies log(n) ≤ (4 + log 4) * a(n) and a(n) ≤ n + 2.
4. a(1), ..., a(10) are 2, 3, 4, 4, 3, 5, 4, 6, 6, 7, as in the data.
Not covered: the weak Grimm conjecture for intervals of length k ≥ 10 when n is smaller than the least common multiple of
1, ..., k-1; Grimm's conjecture itself, which asks for a different prime divisor for each member of the interval; and Pavlov's
remark of 2017.

## How it is settled
Suppose the product has fewer than k prime factors. For each of them mark a member of the interval that it divides to the
highest power. Some member m is not marked. Each prime power dividing m also divides a marked member different from m, hence
the difference of the two, which is at most k-1. So m divides the least common multiple of 1, ..., k-1, and m > n gives a
contradiction. This is a familiar argument of Erdős. Part 2 is part 1, with lcm(1, ..., 6) = 60, lcm(1, ..., 7) = 420 and lcm(1, ..., 8) = 840, and a finite
check of the smaller n. Part 3 uses Chebyshev's bound for the least common multiple, which is in Mathlib, and the fact that at most
half of the numbers up to N, plus one, are primes.

## Earlier work
The parent statement is the weak Grimm conjecture, but it also admits n = 0, and it was disproved with n = 0, k = 1, where the
interval is just the number 1. Review issue 111369 by jswiergo, confirmed by Valentinhse and cole-dexter. The results here are
elementary, and stronger bounds of this kind are known in the literature on Grimm's conjecture (Erdős and Selfridge, and
Ramachandra, Shorey and Tijdeman); they are mentioned from memory and not used.
-/

namespace OMA.S_oeis_a101083_c2

/-- The number of distinct prime factors of the product (n+1)(n+2)...(n+k). -/
def omegaProd (n k : ℕ) : ℕ := (∏ i ∈ Finset.Icc 1 k, (n + i)).primeFactors.card

/-- k is the value a(n) of A101083: the largest k for which (n+1)...(n+k) has at least k distinct prime factors. -/
def IsValue (n k : ℕ) : Prop := IsGreatest {j : ℕ | j ≤ omegaProd n j} k

/-- The least common multiple of 1, 2, ..., m; it is 1 for m = 0. -/
def lcmTo (m : ℕ) : ℕ := (Finset.Icc 1 m).lcm id

theorem main :
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → lcmTo (k - 1) ≤ n → k ≤ omegaProd n k) ∧
    (∀ n k : ℕ, 1 ≤ n → k ≤ 9 → (∀ m ∈ Finset.Icc (n + 1) (n + k), ¬ m.Prime) → k ≤ omegaProd n k) ∧
    (∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, IsValue n k ∧ Real.log n ≤ (4 + Real.log 4) * k ∧ k ≤ n + 2) ∧
    (IsValue 1 2 ∧ IsValue 2 3 ∧ IsValue 3 4 ∧ IsValue 4 4 ∧ IsValue 5 3 ∧ IsValue 6 5 ∧ IsValue 7 4 ∧
      IsValue 8 6 ∧ IsValue 9 6 ∧ IsValue 10 7) := by
  sorry

end OMA.S_oeis_a101083_c2
