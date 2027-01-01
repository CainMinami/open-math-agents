-- corrects: oeis-a000704
import Mathlib

/-!
# A000704: the even involutions themselves, and Mathar's recurrence for their number

Source: https://oeis.org/A000704
Credit: the earlier edition of this problem (statements/oeis-a000704.lean on main) defines the
sequence by the entry's formula and states Mathar's recurrence; this edition keeps that statement
unchanged and adds the objects the entry names.

## The entry

A000704 (offset 0, N. J. A. Sloane and J. H. Conway) is named: number of degree-n even
permutations of order dividing 2. Data 1, 1, 1, 1, 4, 16, 46, 106, 316, 1324, ... The formula
section gives a(n) = Sum_{i = 0..floor(n/4)} C(n, 4i) (4i-1)!! (Ralf Stephan, May 08 2007, corrected
by Sean A. Irvine, Mar 01 2011) and R. J. Mathar's conjecture (Jun 03 2014):
a(n) -3*a(n-1) +3*a(n-2) -a(n-3) -(n-1)*(n-3)*a(n-4) +(n-3)*(n-4)*a(n-5) = 0.

## The objects

A degree-n permutation is an element of `Equiv.Perm (Fin n)`; it is even when its sign is 1, and
its order divides 2 exactly when its square is the identity. `N n` is the number of such
permutations, the number the entry names.

## Conventions

For n = 0 the only permutation is the identity, which is even and squares to the identity, so
N 0 = 1, the entry's term at offset 0. The identity is counted for every n (its order is 1).

## What is stated

`matchings n k` is C(n, 2k) (2k-1)!!, the number of involutions of n labels with exactly k
transpositions, and `a n` sums it over the even k, as in the earlier edition. Part (i) says that
the number of even permutations of [n] of order dividing 2 is `a n` -- the clause the entry's
name supplies and the earlier edition left out. Part (ii) is the earlier edition's statement of
Mathar's recurrence for every n >= 5, repeated here word for word.

## Earlier work

The name, the data, the formula and the conjecture are the OEIS entry's (A000704, with the
contributors named above). The definitions `matchings` and `a` and the statement of the recurrence
are the earlier edition's. The enumeration of the named objects and its identification with `a n`
are this edition's; the count behind it is the classical count of permutations of a given cycle
type, which Mathlib provides as `Equiv.Perm.card_of_cycleType`. No public Lean formalisation of
part (i) was found.
-/

namespace OMA.S_oeis_a000704_c2

open Finset

/-- The count of involutions on `n` labels with exactly `k` transpositions. -/
def matchings (n k : ℕ) : ℕ :=
  n.choose (2 * k) * (2 * k - 1).doubleFactorial

/-- The binomial and double factorial formula for A000704. -/
def a (n : ℕ) : ℕ := ∑ j ∈ range (n / 4 + 1), matchings n (2 * j)

/-- The number of even permutations of [n] whose order divides 2. -/
def N (n : ℕ) : ℕ :=
  (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ ^ 2 = 1 ∧ Equiv.Perm.sign σ = 1).card

/-- (i) The count of the named objects is `a n`; (ii) Mathar's recurrence, for n >= 5. -/
theorem main : (∀ n : ℕ, N n = a n) ∧
    (∀ n : ℕ, 5 ≤ n →
      (a n : ℤ) - 3 * a (n - 1) + 3 * a (n - 2) - a (n - 3) -
        ((n : ℤ) - 1) * ((n : ℤ) - 3) * a (n - 4) +
          ((n : ℤ) - 3) * ((n : ℤ) - 4) * a (n - 5) = 0) := by
  sorry

end OMA.S_oeis_a000704_c2
