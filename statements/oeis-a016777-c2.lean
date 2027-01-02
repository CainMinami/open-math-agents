-- corrects: oeis-a016777
import Mathlib

/-!
# A016777 : partial results on the Erdos-Sarkozy bound 3n - 2 for sets in which no element divides the sum of two larger ones

Source: https://oeis.org/A016777
Credit: @pankajarm

## The entry
Name: a(n) = 3*n + 1. Comment (Charles R Greathouse IV, Feb 06 2023): Erdős & Sárközy conjecture that a set of n
positive integers with property P must have some element at least a(n-1) = 3n - 2. Property P states that, for x, y,
and z in the set and z < x, y, z does not divide x+y. An example of such a set is {2n-1, 2n, ..., 3n-2}. Bedert proves
this for large enough n. (This is an upper bound, and is exact for all known n; I have verified it for n up to 12.)

## What is stated
This is a PARTIAL result towards the conjecture. Property P is read as in the entry: x and y are any two elements
larger than z, and x = y is allowed.
1. The example in the entry is right for every n >= 1: the integers from 2n - 1 to 3n - 2 form a set of n positive
   integers with property P. So the conjectured bound 3n - 2 could not be raised for any n.
2. The conjecture holds, for every n >= 1, for the sets of n positive integers with property P in which no element is
   more than twice another one: such a set has an element that is at least 3n - 2.
3. For every n >= 1 and every set of n positive integers with property P, with no further condition, some element is at
   least 2n - 1.
In main the bounds are written 3n <= a + 2 and 2n <= a + 1, which avoids cut-off subtraction.
Not covered: the conjecture itself for sets whose largest element is more than twice the smallest, neither for all n
nor for large n (the result of Bedert named in the entry is not proved here).

## How it is settled
Let m be the least and N the largest element. Two elements above m never have a sum divisible by m. For 2, if
2N < 3m the set lies in an interval of N - m + 1 integers, which is enough; otherwise N < 2m, and among the integers
from 3m - N to N at most one of x and 3m - x is in the set, and x = 3m / 2 is not. For 3, the same pairing is used in each
block between consecutive multiples of m, so a block holds at most (m - 1) / 2 elements. These are short counting
arguments of our own; bounds of this elementary kind should be regarded as known.

## Earlier work
The parent statement required x and y to be different. Then {1, 2} has the property for lack of two larger elements,
so the statement was refuted at n = 2, which says nothing about the conjecture. This was reported in review issue 301863
(Ezio99), which also checks by computer that the bound 3n - 2 is exact for n <= 8 in the reading used here.
-/

namespace OMA.S_oeis_a016777_c2

/-- Property P: no element z divides x + y for elements x, y larger than z (x = y is allowed). -/
def PropP (A : Finset ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, z < x → z < y → ¬ z ∣ x + y

theorem main :
    (∀ n : ℕ, 1 ≤ n →
      (Finset.Icc (2 * n - 1) (3 * n - 2)).card = n ∧
      (∀ a ∈ Finset.Icc (2 * n - 1) (3 * n - 2), 0 < a) ∧
      PropP (Finset.Icc (2 * n - 1) (3 * n - 2))) ∧
    (∀ (n : ℕ) (A : Finset ℕ), 1 ≤ n → A.card = n → (∀ a ∈ A, 0 < a) → PropP A →
      (∀ x ∈ A, ∀ z ∈ A, x ≤ 2 * z) → ∃ a ∈ A, 3 * n ≤ a + 2) ∧
    (∀ (n : ℕ) (A : Finset ℕ), 1 ≤ n → A.card = n → (∀ a ∈ A, 0 < a) → PropP A →
      ∃ a ∈ A, 2 * n ≤ a + 1) := by
  sorry

end OMA.S_oeis_a016777_c2
