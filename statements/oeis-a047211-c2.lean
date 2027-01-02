-- corrects: oeis-a047211
import Mathlib

/-!
# A047211 : one direction of Arndt's conjecture on irreducible characteristic polynomials of skew band matrices

Source: https://oeis.org/A047211
Credit: @pankajarm

## The entry
Name: Numbers that are congruent to {2, 4} mod 5. Comment (Joerg Arndt, Aug 10 2011; the entry notes that the
conjecture was corrected by John M. Campbell, Aug 25 2011): Conjecture: n such that the characteristic polynomial of
M(n) is irreducible over the rationals where M(n) is an n X n matrix with ones on the skew diagonal and below it and
the skew line two positions above it and otherwise zeros; see example for one such matrix. Tested up to n=177.

## What is stated
This is a PARTIAL result: one of the two directions of the conjecture, for all n >= 2.
1. If n >= 2 and the characteristic polynomial of M(n) is irreducible over the rationals, then n is in the sequence,
   that is, n is congruent to 2 or 4 mod 5.
2. The reason, for all n >= 1: the characteristic polynomial has the rational root 1 when n is congruent to 0, 1 or 3
   mod 10, and the rational root -1 when n is congruent to 5, 6 or 8 mod 10.
3. For n = 2, the first term of the sequence, the polynomial is irreducible.
Rows and columns are indexed from 0 to n - 1. The skew diagonal is i + j = n - 1, below it is i + j > n - 1, and the
skew line two positions above it is i + j = n - 3. For n = 7 this is the matrix printed in the entry.
The size n = 1 is left out of 1: every polynomial of degree 1 is irreducible, and the sequence starts at 2.
Not covered: the other direction of the conjecture, that the polynomial is irreducible for every n congruent to 2 or 4
mod 5; here this is shown only for n = 2.

## How it is settled
An explicit eigenvector for the eigenvalue 1 or -1 is given in each case. Its entries repeat with period 10 (with the
last entry changed when 5 divides n), and the eigenvector equation is a check over the residues mod 10. A polynomial of
degree n >= 2 with a rational root is reducible. The eigenvectors were found by computing small cases.

## Earlier work
The parent statement included n = 1, where the polynomial X - 1 is irreducible although 1 is not in the sequence, and it
was refuted by that case alone (pull request 14119). The review flag points this out and notes that the conjecture
for n >= 2 was untouched.
-/

namespace OMA.S_oeis_a047211_c2

/-- A047211: the numbers congruent to 2 or 4 mod 5. -/
def A047211 : Set ℕ := {n | n % 5 = 2 ∨ n % 5 = 4}

/-- The matrix M(n): ones on and below the skew diagonal and on the skew line two positions above it. -/
def M (n : ℕ) : Matrix (Fin n) (Fin n) ℚ :=
  fun i j => if n ≤ i.val + j.val + 1 ∨ i.val + j.val + 3 = n then 1 else 0

theorem main :
    (∀ n : ℕ, 2 ≤ n → Irreducible (M n).charpoly → n ∈ A047211) ∧
    (∀ n : ℕ, 1 ≤ n →
      ((n % 10 = 0 ∨ n % 10 = 1 ∨ n % 10 = 3) → (M n).charpoly.IsRoot 1) ∧
      ((n % 10 = 5 ∨ n % 10 = 6 ∨ n % 10 = 8) → (M n).charpoly.IsRoot (-1))) ∧
    (2 ∈ A047211 ∧ Irreducible (M 2).charpoly) := by
  sorry

end OMA.S_oeis_a047211_c2
