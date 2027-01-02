-- corrects: mo-237098
import Mathlib

/-!
Rational d-simplices, https://mathoverflow.net/questions/237098
Credit: @Harry-Jing

The source calls a simplex in R^d rational when the measure of each of its k-dimensional faces,
k >= 1, is rational (edge lengths, face areas, ..., volume), and asks for which d it is known that
there are infinitely many pairwise non-similar rational d-simplices (an update of Guy, Unsolved
Problems in Number Theory, D22). The answer recorded in the source (comments by j.c. and Moritz
Firsching, accepted in the update of the question): infinite families are known up to d = 3
(Heron triangles for d = 2; R. H. Buchholz, Perfect pyramids, Bull. Austral. Math. Soc. 45 (1992),
doi 10.1017/S0004972700030252, for d = 3), and none is known for d >= 4.

This edition states the positive part of that answer in full: for d = 2 and for d = 3 there is an
infinite sequence of rational d-simplices in R^d, no two of which are similar. It is a partial
answer (kind B), because the other half of the answer is a report on the state of knowledge:
whether there are infinitely many, or any, rational d-simplices for d >= 4 is open and NOT covered.
The case d = 1 is not covered either (all segments are similar, so the count there is one).

The earlier statement only had the Pythagorean identity and a monotone ratio of rationals for
d = 2, with no simplices, no face measures and no dimension 3.

Conventions. A d-simplex is a family of d + 1 affinely independent points of
EuclideanSpace R (Fin d). Its k-faces are listed once each by the strictly increasing maps
Fin (k + 1) -> Fin (d + 1). The k-dimensional measure of a face with vertices q 0, ..., q k is
sqrt (det G) / k!, G the Gram matrix of the vectors q i - q 0 (the usual volume formula; its value
does not depend on the order of the vertices). Two simplices are similar when, after some
relabelling of the vertices, all mutual distances are proportional (Mathlib Similar), which is the
same as being mapped onto one another by a similarity of R^d.
-/

namespace OMA.S_mo_237098_c2

/-- The `k`-dimensional measure of the simplex with vertices `q 0, ..., q k` in `R^d`:
`sqrt (det G) / k!`, where `G` is the Gram matrix of the `k` vectors `q i - q 0`, `1 ≤ i ≤ k`
(length for `k = 1`, area for `k = 2`, volume for `k = 3`). -/
noncomputable def simplexMeasure {d k : ℕ} (q : Fin (k + 1) → EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.sqrt (Matrix.gram ℝ fun i : Fin k => q i.succ - q 0).det / (k.factorial : ℝ)

/-- A rational `d`-simplex: `d + 1` affinely independent points of `R^d` such that every face of
every dimension `k ≥ 1` (given by a strictly increasing choice of `k + 1` vertices) has rational
`k`-dimensional measure. -/
def IsRationalSimplex {d : ℕ} (p : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) : Prop :=
  AffineIndependent ℝ p ∧
    ∀ k : ℕ, 1 ≤ k → ∀ f : Fin (k + 1) → Fin (d + 1), StrictMono f →
      ∃ r : ℚ, simplexMeasure (p ∘ f) = (r : ℝ)

/-- Two `d`-simplices are similar when, for some matching of their vertices, all mutual distances
are in one common nonzero ratio. -/
def SimilarSimplices {d : ℕ} (p q : Fin (d + 1) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ σ : Equiv.Perm (Fin (d + 1)), Similar (p ∘ σ) q

theorem main : ∀ d : ℕ, d = 2 ∨ d = 3 →
    ∃ T : ℕ → Fin (d + 1) → EuclideanSpace ℝ (Fin d),
      (∀ n, IsRationalSimplex (T n)) ∧ ∀ m n, m ≠ n → ¬ SimilarSimplices (T m) (T n) := by sorry

end OMA.S_mo_237098_c2
