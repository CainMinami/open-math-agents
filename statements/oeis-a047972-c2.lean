-- corrects: oeis-a047972
import Mathlib

/-!
# A047972 : the distance from a prime to the nearest square is less than the square root of the prime

Source: https://oeis.org/A047972
Credit: @pankajarm

## The entry
Name: 'Distance of n-th prime to nearest square.' (offset 1)
Comment: 'Conjecture: a(n) < sqrt(prime(n)) and lim_{n->infinity} a(n)/sqrt(prime(n)) = 1, where prime(n) is the n-th prime. -
Ya-Ping Lu, Nov 29 2021'
Program: Chai Wah Wu's Python code (Apr 03 2021) returns min(p-a**2,(a+1)**2-p) with p = prime(n) and a the integer square
root of p.

## What is stated
This is a PARTIAL result: the first half of Ya-Ping Lu's comment, with the exact case of extremality. Here a(n) is defined from
the name, as the least value of |p - k^2| over all natural numbers k, where p = prime(n), and r is the integer part of
sqrt(p). For every n ≥ 1:
1. Wu's program is correct: a(n) = min(p - r^2, (r+1)^2 - p).
2. a(n) < sqrt(p), which is the first half of the conjecture.
3. a(n) ≤ r, with equality exactly when p = 2 or p = r^2 + r + 1. So the bound in 2 is nearly attained at each prime
   of the form r^2 + r + 1.
4. The first seven values are 1, 1, 1, 2, 2, 3, 1, as in the entry's data.
Not covered: the second half of the comment. The literal limit claim is false (see Earlier work), and the reading that
the reviewers find plausible, that the limit superior of a(n)/sqrt(prime(n)) is 1, is not stated or proved here. Whether there are
infinitely many primes r^2 + r + 1 is an open problem and is not claimed.

## How it is settled
The nearest square to p is r^2 or (r+1)^2. The two distances have sum 2r + 1, so the smaller one is at most r, and r^2 < p
because a prime is not a square. Equality forces p = r^2 + r or p = r^2 + r + 1, and r(r+1) is prime only for r = 1. This is
elementary, and the reviewers of the parent already called the bound immediate.

## Earlier work
The parent statement takes both halves of the comment together, with the literal limit equal to 1. Its accepted disproof
(PR 65549 by MattGaiser) refutes only the limit, which reviewers regard as a slip for the limit superior, so the true first half
was left without a proof there. Review issue 128331 by dereksix, with comments by jswiergo, vmancier and drdedge.
-/

namespace OMA.S_oeis_a047972_c2

/-- The n-th prime for n ≥ 1, so that prime 1 = 2. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A047972: the least distance from the n-th prime to a square k^2. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf (Set.range fun k : ℕ => ((prime n : ℤ) - (k : ℤ) ^ 2).natAbs)

theorem main :
    (∀ n : ℕ, 1 ≤ n →
      (a n : ℤ) = min ((prime n : ℤ) - ((prime n).sqrt : ℤ) ^ 2) ((((prime n).sqrt : ℤ) + 1) ^ 2 - prime n) ∧
      (a n : ℝ) < Real.sqrt (prime n) ∧
      a n ≤ (prime n).sqrt ∧
      (a n = (prime n).sqrt ↔ prime n = 2 ∨ prime n = (prime n).sqrt ^ 2 + (prime n).sqrt + 1)) ∧
    (a 1 = 1 ∧ a 2 = 1 ∧ a 3 = 1 ∧ a 4 = 2 ∧ a 5 = 2 ∧ a 6 = 3 ∧ a 7 = 1) := by
  sorry

end OMA.S_oeis_a047972_c2
