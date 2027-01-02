-- corrects: oeis-a002120
import Mathlib

/-!
# A002120 : MacMahon's signed prime recurrence, in terms of Goldbach representation counts

Source: https://oeis.org/A002120
Credit: @pankajarm

## The entry
Name: 'a(1) = 0, a(2) = -2; for n > 2, a(n) + a(n-2) - a(n-3) - a(n-5) - ... - a(n-p) = (-1)^(n+1)*n if n is
prime, otherwise = 0, where p = largest prime < n.'
Comment: 'Arises in studying the Goldbach conjecture.'
Formula: 'a(n) = (-1)^(n+1)*n*A010051(n)+Sum_{k=1..n-1} (-1)^(n-k+1)*A010051(n-k)*a(k). - Vladeta Jovovic,
May 08 2003' (A010051 is the indicator function of the primes).

## What is stated
This is BACKGROUND about the sequence; the entry poses no conjecture. For every integer sequence a that satisfies the
entry's name (offset 1; the value a 0 is left free and is never used):
1. Jovovic's formula holds for every n ≥ 1.
2. A closed formula that explains the comment about Goldbach holds for every n ≥ 1, as an identity of rationals:
   a(n) = n * Sum_{k=1..n} (-1)^(n+k) * r_k(n) / k, where r_k(n) is the number of ordered k-tuples of primes with sum n.
   So r_2(n), the number of ordered Goldbach representations of n, enters a(n) with coefficient (-1)^n * n / 2.
3. The values a(3), ..., a(12) are 3, 2, 0, 1, 7, 2, -6, 8, 22, -7, as in the entry's data.
Formula 2 is not written in the entry; it is added here.
Not covered: nothing is claimed about the Goldbach conjecture itself, and nothing about the size or sign of a(n).

## How it is settled
Put b(n) = (-1)^n a(n), and let P be the power series whose coefficient at n is 1 for n prime and 0 otherwise. The
recurrence says B * (1 + P) = -X P'. So B = -X (log(1 + P))', and expanding the logarithm gives formula 2, because the
coefficient of P^k at n is r_k(n). This is Newton's relation between power sums and elementary symmetric functions, which
is in the spirit of MacMahon's title; the argument is standard.

## Earlier work
The parent statement asserts only that exactly one sequence satisfies the recurrence, which is immediate for any such
recurrence and is not a claim of the entry. Review issue 198622 by CydeWeys, confirmed by Cameron-Lyons and mradon1337.
The results here are elementary.
-/

namespace OMA.S_oeis_a002120_c2

/-- The name of A002120. The odd primes q < n contribute -a(n-q), the prime 2 contributes +a(n-2). -/
def IsA002120 (a : ℕ → ℤ) : Prop :=
  a 1 = 0 ∧ a 2 = -2 ∧ ∀ n : ℕ, 2 < n →
    a n + a (n - 2) - ∑ q ∈ (Finset.range n).filter (fun q => q.Prime ∧ q ≠ 2), a (n - q)
      = if n.Prime then (-1 : ℤ) ^ (n + 1) * n else 0

/-- A010051, the indicator function of the primes. -/
def primeInd (n : ℕ) : ℤ := if n.Prime then 1 else 0

/-- The number of ordered k-tuples of primes with sum n. -/
def primeTuples (k n : ℕ) : ℕ :=
  ((Finset.Nat.antidiagonalTuple k n).filter (fun f => ∀ i, (f i).Prime)).card

theorem main : ∀ a : ℕ → ℤ, IsA002120 a →
    (∀ n : ℕ, 1 ≤ n → a n = (-1 : ℤ) ^ (n + 1) * n * primeInd n
        + ∑ k ∈ Finset.Icc 1 (n - 1), (-1 : ℤ) ^ (n - k + 1) * primeInd (n - k) * a k) ∧
    (∀ n : ℕ, 1 ≤ n →
      (a n : ℚ) = n * ∑ k ∈ Finset.Icc 1 n, (-1 : ℚ) ^ (n + k) * (primeTuples k n : ℚ) / k) ∧
    (a 3 = 3 ∧ a 4 = 2 ∧ a 5 = 0 ∧ a 6 = 1 ∧ a 7 = 7 ∧ a 8 = 2 ∧ a 9 = -6 ∧ a 10 = 8 ∧ a 11 = 22 ∧ a 12 = -7) := by
  sorry

end OMA.S_oeis_a002120_c2
