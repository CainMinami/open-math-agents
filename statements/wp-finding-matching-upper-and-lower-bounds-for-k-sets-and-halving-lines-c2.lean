-- corrects: wp-finding-matching-upper-and-lower-bounds-for-k-sets-and-halving-lines
import Mathlib

/-!
Finding matching upper and lower bounds for k-sets and halving lines, https://en.wikipedia.org/wiki/K-set_(geometry)
Credit: @Harry-Jing

What the source asks: how large the number of k-sets of a set of n points in the plane can be (a k-set is a subset of
k points that a line strictly separates from the remaining points), and how large the number of halving lines can be.
The source gives an upper bound O(n k^(1/3)) and a much smaller lower bound; matching the two is the open problem.

What this edition states: a PARTIAL ANSWER, namely the upper bound that the source reports as the best known one,
Dey's theorem (T. K. Dey, Improved bounds for planar k-sets and related problems, Discrete Comput. Geom. 19 (1998),
373-382, https://doi.org/10.1007/PL00009354): there is an absolute constant C such that every finite set S of n points
in the Euclidean plane has at most C n k^(1/3) k-sets for every k at least 1, and at most C n^(4/3) halving lines.
No general position is assumed, and no relation between k and n.

What is NOT covered: the lower bounds (Erdos-Lovasz-Simmons-Straus, Toth), hence the gap between the bounds, which is
still open; the value of the constant; dimensions three and higher.

What the earlier statement got wrong: it counted the points on each side of the chords of one explicit point set on a
parabola, and said nothing about the number of k-sets or halving lines of an arbitrary point set.

Conventions: a line is written as the set of x with (inner product of u and x) = c, for a nonzero vector u and a real
c. A halving line is the second notion of the source: a line through at least two points of S that bisects the
remaining points, that is, the numbers of points of S on its two open sides differ by at most one. When the line
contains exactly two points of S this is equality for even n, and the numbers (n-1)/2 and (n-3)/2 for odd n, as in the
source. Lines are counted as sets of points, so a line is counted once. Finiteness of both families is part of the
statement, so that the cardinality `Set.ncard` is the true one. The case k = 0 is excluded because the empty set is
then the only k-set while k^(1/3) = 0.
-/

namespace OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines_c2

/-- The Euclidean plane. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- `A` is a `k`-set of the finite point set `S`: a subset of `S` with exactly `k` elements such that some line
`{x | ⟪u, x⟫ = c}` (with `u ≠ 0`) strictly separates `A` from the remaining points of `S`. -/
def IsKSet (S : Finset Plane) (k : ℕ) (A : Finset Plane) : Prop :=
  A ⊆ S ∧ A.card = k ∧ ∃ (u : Plane) (c : ℝ), u ≠ 0 ∧
    (∀ p ∈ A, c < inner ℝ u p) ∧ (∀ p ∈ S, p ∉ A → inner ℝ u p < c)

/-- `L` is a halving line of the finite point set `S`: a line `{x | ⟪u, x⟫ = c}` (with `u ≠ 0`) that contains at least
two points of `S` and bisects the remaining ones: the numbers of points of `S` strictly on its two sides differ by at
most one. -/
def IsHalvingLine (S : Finset Plane) (L : Set Plane) : Prop :=
  ∃ (u : Plane) (c : ℝ), u ≠ 0 ∧ L = {x | inner ℝ u x = c} ∧
    2 ≤ (S.filter fun p => inner ℝ u p = c).card ∧
    (S.filter fun p => inner ℝ u p < c).card ≤ (S.filter fun p => c < inner ℝ u p).card + 1 ∧
    (S.filter fun p => c < inner ℝ u p).card ≤ (S.filter fun p => inner ℝ u p < c).card + 1

theorem main : ∃ C : ℝ, 0 < C ∧ ∀ S : Finset Plane,
    (∀ k : ℕ, 1 ≤ k →
      {A : Finset Plane | IsKSet S k A}.Finite ∧
      ({A : Finset Plane | IsKSet S k A}.ncard : ℝ) ≤ C * (S.card : ℝ) * (k : ℝ) ^ ((1 : ℝ) / 3)) ∧
    ({L : Set Plane | IsHalvingLine S L}.Finite ∧
      ({L : Set Plane | IsHalvingLine S L}.ncard : ℝ) ≤ C * (S.card : ℝ) ^ ((4 : ℝ) / 3)) := by sorry

end OMA.S_wp_finding_matching_upper_and_lower_bounds_for_k_sets_and_halving_lines_c2
