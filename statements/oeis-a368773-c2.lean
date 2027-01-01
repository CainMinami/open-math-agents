-- corrects: oeis-a368773
import Mathlib

/-!
# A368773: Mathar's recurrence for the antidiagonal sums of A059450
Source: https://oeis.org/A368773 (sequence by Joerg Arndt, 2024; the conjecture is by
R. J. Mathar, Mar 25 2024).

A368773 is defined as the sequence of antidiagonal sums of the triangle A059450, where A059450 is
given by T(0,0) = 1, T(n,k) = 0 for k > n, and otherwise
T(n,k) = Sum_{j=0..k-1} T(n,j) + Sum_{j=1..n-k} T(n-j,k).
Mathar conjectured that A368773 is D-finite with the recurrence
+(n+1)*a(n) +3*(-1)*a(n-1) +(-10*n+11)*a(n-2) +3*a(n-3) +9*(n-4)*a(n-4) = 0.
The question is whether this recurrence holds.

The earlier statement oeis-a368773 defined a(n) through an algebraic generating function that the
entry only calls apparent, instead of from A059450, so it did not settle the conjecture
(community review, PR 9167).

How `main` matches the question. `T` is A059450 defined by exactly its OEIS recurrence; the
second sum `Sum_{j=1..n-k} T(n-j,k)` is written over `j : Fin (n - k)` with `j + 1` in place of
`j`. It reproduces the OEIS rows (1; 1,1; 2,3,5; 4,8,17,29; 8,20,50,107,185; ...).
`a n = Sum_{j=0..floor(n/2)} T(n-j, j)` is Mathar's own Maple program for A368773; the omitted
entries of the antidiagonal (j > n/2) are 0 because then j > n - j. It reproduces the listed
data 1, 1, 3, 7, 21, 53, 159, 419, 1257, 3401. `main` states the recurrence, with the coefficients
written as in the entry, for every n ≥ 4, over ℤ. The range n ≥ 4 is the one where every index
is a term of the sequence; with a(m) = 0 for m < 0 the relation would fail at n = 0, 1, 2, 3
(at n = 0 the left side is 1). D-finiteness is what the recurrence gives, since its leading
coefficient n + 1 never vanishes.

Prior work: R. J. Mathar (the conjecture and the Maple program, OEIS A368773);
M. Somos (bivariate g.f. of A059450, OEIS A059450, stated without proof); C. Coker,
"Enumerating a class of lattice paths", Discrete Math. 271 (2003) (generating functions of the
diagonals); J.-L. Baril and J. L. Ramírez, "Enumeration of paths in a hexagonal circle packing",
arXiv:2511.13446, Discrete Math. 349 (2026) 115194, Corollary 2 (a g.f. whose coefficients they
observe to match A368773); J. L. Ramírez Ramírez added g.f.s to the entry on Dec 01 2026. No proof
of the recurrence for the antidiagonal sums was found.
Statement and proof: @mjkang-estrella with Claude Opus 5.5.
-/

namespace OMA.S_oeis_a368773_c2

/-- The triangle A059450: `T 0 0 = 1`, `T n k = 0` for `k > n`, and otherwise
`T n k = Sum_{j=0..k-1} T n j + Sum_{j=1..n-k} T (n-j) k`
(the second sum is indexed by `j : Fin (n - k)`, standing for `j + 1`). -/
def T (n k : ℕ) : ℕ :=
  if n < k then 0
  else if n = 0 ∧ k = 0 then 1
  else (∑ j : Fin k, T n j) + ∑ j : Fin (n - k), T (n - (j + 1)) k
termination_by n + k
decreasing_by
  · have := j.isLt; omega
  · have := j.isLt; omega

/-- A368773: the antidiagonal sums of A059450, `a n = Sum_{j=0..floor(n/2)} T (n-j) j`
(Mathar's Maple definition). -/
def a (n : ℕ) : ℕ := ∑ j ∈ Finset.range (n / 2 + 1), T (n - j) j

/-- Mathar's conjecture: for every `n ≥ 4`,
`(n+1) a(n) + 3·(-1)·a(n-1) + (-10n+11) a(n-2) + 3 a(n-3) + 9 (n-4) a(n-4) = 0`. -/
theorem main : ∀ n : ℕ, 4 ≤ n →
    ((n : ℤ) + 1) * a n + 3 * (-1) * a (n - 1) + (-10 * (n : ℤ) + 11) * a (n - 2) +
      3 * a (n - 3) + 9 * ((n : ℤ) - 4) * a (n - 4) = 0 := by
  sorry

end OMA.S_oeis_a368773_c2
