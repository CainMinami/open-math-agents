-- corrects: oeis-a007508
import Mathlib

/-!
# A007508 : Pavlov's composite-pair formula for the number of twin prime pairs below 10^n

Source: https://oeis.org/A007508
Credit: @pankajarm

## The entry
Name: Number of twin prime pairs below 10^n. Offset 1, data 2, 8, 35, 205, ...
Formula (Sergey Pavlov, Apr 08 2021): For any n, a(n) = qcc(x) - (10^n - pi(10^n) - pi(10^n + 2) + 1)
where qcc(x) is the number of common composite numbers c <= 10^n such that c and c' = c + 2 both are
composite (trivial).
Comment (Sergey Pavlov, Apr 08 2021): Theorem. While g is even, g > 0, number of primes p < x (x is an
integer) such that p' = p + g is also prime, could be written as
qpg(x) = qcc(x) - (x - pi(x) - pi(x + g) + 1) where qcc(x) is the number of common composite numbers
c <= x such that c and c' = c + g both are composite.

## What is stated
This is BACKGROUND: it settles two claims made in the entry, not an open problem. All identities are between
integers, so no subtraction is cut off at zero, and pi is the usual prime counting function (primes <= the argument).
1. The formula for a(n) is correct for every n >= 1. Here a(n) counts the p with p and p + 2 prime
   and p + 2 < 10^n.
2. For every gap g > 0 (even or odd) and every x >= 1, the number of primes p <= x with p + g prime equals
   qcc(x) - (x - pi(x) - pi(x + g) + (pi(g + 1) - 1)). So the constant in the comment should be pi(g + 1) - 1.
   For g = 2 this is 1, in agreement with the formula in 1.
3. The general identity of the comment, with the constant 1, is wrong for every even g >= 4 and every x >= 1,
   whether one counts primes p <= x or primes p < x.
4. The first two values are a(1) = 2 and a(2) = 8, as in the data.
Not covered: any statement on the growth of a(n), the comparison with the Hardy-Littlewood prediction, the
approximation by e * pi(10^n) / (5 n - 5), the values from a(3) on, or whether a(n) is unbounded (the twin prime
conjecture).

## How it is settled
Each c with 2 <= c <= x is of one of four kinds, as c and c + g are prime or composite, so the identity is
inclusion and exclusion. It is proved by induction on x. The constant comes from the primes <= g + 1, which
are counted by pi(x + g) but are not of the form c + g with c >= 2. For even g >= 4 it is at least 2.

## Earlier work
The parent statement said only that there is exactly one sequence equal to the twin prime count, which holds for
any defined sequence. This was reported in review issue 213422 (PhantasticUniverse) and confirmed by mradon1337,
jswiergo and CydeWeys. The formula is due to Sergey Pavlov, who calls it trivial; it is elementary.
-/

namespace OMA.S_oeis_a007508_c2

/-- A007508: the number of twin prime pairs (p, p + 2) with both members below 10^n. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (10 ^ n)).filter fun p => p.Prime ∧ (p + 2).Prime ∧ p + 2 < 10 ^ n).card

/-- A composite number: larger than 1 and not prime. -/
def Composite (m : ℕ) : Prop := 1 < m ∧ ¬ m.Prime

instance : DecidablePred Composite := fun m => inferInstanceAs (Decidable (1 < m ∧ ¬ m.Prime))

/-- The number of c with 1 <= c <= x such that c and c + g are both composite. -/
def qcc (g x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter fun c => Composite c ∧ Composite (c + g)).card

/-- The number of primes p <= x such that p + g is prime. -/
def pairsUpTo (g x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter fun p => p.Prime ∧ (p + g).Prime).card

/-- The number of primes p < x such that p + g is prime. -/
def pairsBelow (g x : ℕ) : ℕ :=
  ((Finset.range x).filter fun p => p.Prime ∧ (p + g).Prime).card

theorem main :
    (∀ n : ℕ, 1 ≤ n →
      (a n : ℤ) = qcc 2 (10 ^ n)
        - ((10 : ℤ) ^ n - Nat.primeCounting (10 ^ n) - Nat.primeCounting (10 ^ n + 2) + 1)) ∧
    (∀ g x : ℕ, 0 < g → 1 ≤ x →
      (pairsUpTo g x : ℤ) = qcc g x
        - ((x : ℤ) - Nat.primeCounting x - Nat.primeCounting (x + g)
            + (Nat.primeCounting (g + 1) - 1))) ∧
    (∀ g x : ℕ, Even g → 4 ≤ g → 1 ≤ x →
      (pairsUpTo g x : ℤ) ≠ qcc g x
        - ((x : ℤ) - Nat.primeCounting x - Nat.primeCounting (x + g) + 1) ∧
      (pairsBelow g x : ℤ) ≠ qcc g x
        - ((x : ℤ) - Nat.primeCounting x - Nat.primeCounting (x + g) + 1)) ∧
    a 1 = 2 ∧ a 2 = 8 := by
  sorry

end OMA.S_oeis_a007508_c2
