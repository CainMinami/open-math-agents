-- corrects: oeis-a127925
import Mathlib

/-!
# A127925 : Ordowski's conjecture on midpoint convex primes holds at all primes, and follows from pi(2n) ≤ 2 pi(n)

Source: https://oeis.org/A127925
Credit: @pankajarm

## The entry
Name: 'Primes p such that 2p < prime(k-i) + prime(k+i) for i=1..k-1, where p=prime(k).' (offset 1; data 3, 7, 19, 23, 43,
47, 73, ...)
Comments, Thomas Ordowski, Jun 01 2026: 'Equivalently, numbers k > 1 such that 2*pi(k) > pi(k-m) + pi(k+m) for every 0 < m
< k, where the pi function is A000720. Conjecture: these are the numbers k > 1 for which 2*pi(k) = pi(k-m) + pi(k+m) has no
solution 0 < m < k. The conjecture is true if and only if for every composite number k this equation has such a solution m.'

## What is stated
This is a PARTIAL result: the conjecture is proved here at every prime k and at every composite k for which k + 1 is not prime;
for the remaining k it is reduced to an inequality that is known in the literature but is not proved here.
The prime 2 is not a term: the data start with 3, and for p = 2 the range i = 1..0 is empty. So 2 < p is part of the
definition of a term below. In detail, for every k > 1:
1. k is a term if and only if 2 pi(k) > pi(k-m) + pi(k+m) for every 0 < m < k (Ordowski's equivalent form).
2. If k is prime, then k is a term if and only if the equation 2 pi(k) = pi(k-m) + pi(k+m) has no solution 0 < m < k.
3. If neither k nor k + 1 is prime, the equation has a solution, so k behaves as conjectured.
4. The conjecture is equivalent to the claim that the equation has a solution for every composite k (Ordowski's last comment).
5. For each single k, the inequality pi(2k) ≤ 2 pi(k) implies that k behaves as conjectured.
6. Hence, if pi(2n) ≤ 2 pi(n) for every n ≥ 2, then the whole conjecture is true. This inequality is an explicit hypothesis.
Not covered: a proof of pi(2n) ≤ 2 pi(n), which is not in Mathlib. In the literature pi(2x) < 2 pi(x) for x ≥ 11 is a theorem
of Rosser and Schoenfeld (Math. Comp. 29 (1975), 243-269; quoted here from Sondow, arXiv 0907.5232), and a small computation
covers 2 ≤ n ≤ 10. So on paper part 6 settles the conjecture, but this file does not prove it unconditionally.

## How it is settled
Let D(m) = pi(k+m) + pi(k-m) - 2 pi(k). It changes by at most 1 when m grows by 1. For an odd prime k one has D(1) = -1, so
without a zero D stays negative, and this is the equivalent form of being a term. For composite k, D(1) is 0 unless k + 1 is
prime, and then D(1) = 1, while D(k-1) = pi(2k-1) - 2 pi(k); if this is not positive, there is a zero in between. The
equivalent form itself comes from counting the primes on both sides of k.

## Earlier work
The parent statement is the conjecture, but there the prime 2 counts as a term because its range of i is empty, and the
disproof used only 2. Review issue 164875 by du-felix, confirmed by jswiergo and eltociear. The equivalences in parts 1 and 4
are Ordowski's, stated in the entry without proof. The argument here is elementary.
-/

namespace OMA.S_oeis_a127925_c2

/-- The j-th prime for j ≥ 1, so that prime 1 = 2. -/
noncomputable def prime (j : ℕ) : ℕ := Nat.nth Nat.Prime (j - 1)

/-- p is a term of A127925: an odd prime p = prime(k), k = pi(p), with 2p < prime(k-i) + prime(k+i) for i = 1..k-1. -/
def IsTerm (p : ℕ) : Prop :=
  p.Prime ∧ 2 < p ∧ ∀ i : ℕ, 1 ≤ i → i < Nat.primeCounting p →
    2 * p < prime (Nat.primeCounting p - i) + prime (Nat.primeCounting p + i)

/-- The equation 2 pi(k) = pi(k-m) + pi(k+m) has a solution m with 0 < m < k. -/
def HasSolution (k : ℕ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ m < k ∧
    2 * Nat.primeCounting k = Nat.primeCounting (k - m) + Nat.primeCounting (k + m)

/-- Ordowski's conjecture: the terms are the numbers k > 1 for which the equation has no solution. -/
def OrdowskiConjecture : Prop := ∀ k : ℕ, 1 < k → (IsTerm k ↔ ¬ HasSolution k)

theorem main :
    (∀ k : ℕ, 1 < k → (IsTerm k ↔ ∀ m : ℕ, 0 < m → m < k →
      Nat.primeCounting (k - m) + Nat.primeCounting (k + m) < 2 * Nat.primeCounting k)) ∧
    (∀ k : ℕ, k.Prime → (IsTerm k ↔ ¬ HasSolution k)) ∧
    (∀ k : ℕ, 1 < k → ¬ k.Prime → ¬ (k + 1).Prime → HasSolution k ∧ ¬ IsTerm k) ∧
    (OrdowskiConjecture ↔ ∀ k : ℕ, 1 < k → ¬ k.Prime → HasSolution k) ∧
    (∀ k : ℕ, 1 < k → Nat.primeCounting (2 * k) ≤ 2 * Nat.primeCounting k → (IsTerm k ↔ ¬ HasSolution k)) ∧
    ((∀ n : ℕ, 2 ≤ n → Nat.primeCounting (2 * n) ≤ 2 * Nat.primeCounting n) → OrdowskiConjecture) := by
  sorry

end OMA.S_oeis_a127925_c2
