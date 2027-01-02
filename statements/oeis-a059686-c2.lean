-- corrects: oeis-a059686
import Mathlib

/-!
# A059686 : Grimm numbers, existence, the bound a(n) ≤ n + 1, and Grimm's assignment for short intervals

Source: https://oeis.org/A059686
Credit: @pankajarm

## The entry
Name: 'Grimm numbers (1): a(n) = largest k so that for each m in {n+1, n+2, ..., n+k} there corresponds a different prime
factor p_m.' (offset 1)
Comment: 'Guy (2004) discusses some conjectures of Grimm that could produce related sequences.'
Example: 'For n=4 we look at the sequence {5,6,7,8,9,...} ... so k=4, a(4) = 4.'

## What is stated
This is a PARTIAL result towards Grimm's conjecture, which says that distinct prime factors can be chosen for n+1, ..., n+k
whenever all these numbers are composite. With a(n) defined as in the name:
1. For n ≥ 1 the largest k in the name exists, and it is a(n), and a(n) ≤ n + 1.
2. If n ≥ 1, k ≥ 1 and (k-1)^(pi(k-1)) ≤ n, where pi counts primes, then k ≤ a(n). So distinct prime factors can be chosen for
   n+1, ..., n+k, composite or not, when n is large in this sense compared with k.
3. a(n) tends to infinity.
4. a(1) = 2, a(2) = 3, a(3) = 4, a(4) = 4, as in the entry. So the bound in 1 is attained at n = 1, 2, 3.
Not covered: Grimm's conjecture itself, which concerns runs of composites without a size condition on n and is open. The bound in
2 is far from the best known results.

## How it is settled
For 1, the chosen primes are k distinct primes up to n + k, and there are at most (n+k+1)/2 of those. For 2, if every
prime power exactly dividing N = n + i were at most k - 1, then N would be at most (k-1)^(pi(k-1)), so some prime p has its
full power in N at least k; choose that p. If n+i and n+j had the same p, a power of p that is at least k would divide
j - i, which is less than k. This is a standard argument in the literature on Grimm's conjecture.

## Earlier work
The parent states Grimm's conjecture but writes composite as not prime, which lets the number 1 in, and its accepted
disproof uses the run that consists of 1 alone. Review issues 156003 (ArtificyAI) and 159359 (stepsii), confirmed by
chrisstampar and jswiergo. The results here are elementary.
-/

namespace OMA.S_oeis_a059686_c2

/-- It is possible to choose for each of the numbers n+1, ..., n+k a prime factor, all of them different. -/
def HasChoice (n k : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, (∀ i ∈ Finset.Icc 1 k, (f i).Prime ∧ f i ∣ n + i) ∧ Set.InjOn f (Finset.Icc 1 k)

/-- A059686: the largest k such that HasChoice n k. Clause 1 of main shows that it exists for n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := sSup {k | HasChoice n k}

theorem main :
    (∀ n : ℕ, 1 ≤ n → IsGreatest {k | HasChoice n k} (a n) ∧ a n ≤ n + 1) ∧
    (∀ n k : ℕ, 1 ≤ n → 1 ≤ k → (k - 1) ^ Nat.primeCounting (k - 1) ≤ n → k ≤ a n) ∧
    Filter.Tendsto a Filter.atTop Filter.atTop ∧
    (a 1 = 2 ∧ a 2 = 3 ∧ a 3 = 4 ∧ a 4 = 4) := by
  sorry

end OMA.S_oeis_a059686_c2
