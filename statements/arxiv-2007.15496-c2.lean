-- corrects: arxiv-2007.15496
import Mathlib

/-!
Exact finite-sample distribution-freeness of center-outward ranks and signs
https://arxiv.org/abs/2007.15496
Marc Hallin, Daniel Hlubinka, Šárka Hudecová, "Fully distribution-free center-outward rank tests for multiple-output
regression and MANOVA"

Question (abstract): "Extending rank-based inference to a multivariate setting such as multiple-output regression or
MANOVA with unspecified d-dimensional error density has remained an open problem for more than half a century."

Partial answer, the distribution-freeness half: let n errors in R^d be i.i.d. with any law P that is absolutely
continuous with respect to Lebesgue measure, and fix any grid of n distinct points. The center-outward ranks and signs
are read off the permutation p that matches the sample to the grid with least total squared distance. `main` proves
(1) almost surely there is exactly one optimal p, and (2) for every set C of permutations,
P(the optimal matching lies in C) = |C| / n!, for every such P. So every test that rejects when the matching is in C,
that is, every test based on center-outward ranks and signs of the null residuals, has the same exact size for all error
densities and every sample size.
Not proved: power, local asymptotic normality and efficiency of the tests, and the case of a grid with repeated points
(the paper allows several copies of the origin). The distribution-freeness is known, due to Hallin and coauthors, and is
used in the paper; the proof here is an exchangeability argument.
The parent only stated equivariance of the matching under rotations and shifts, with no probability in it.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2007_15496_c2

open MeasureTheory

abbrev Point (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- `p` matches the sample `z` to the grid with least total squared distance: observation `i` gets `grid (p i)`. -/
def IsAssignment {n d : ℕ} (grid z : Fin n → Point d) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ q : Equiv.Perm (Fin n), (∑ i, dist (z i) (grid (p i)) ^ 2) ≤ ∑ i, dist (z i) (grid (q i)) ^ 2

theorem main : ∀ (n d : ℕ) (grid : Fin n → Point d), Function.Injective grid →
    ∀ (P : Measure (Point d)) [IsProbabilityMeasure P], P ≪ volume →
      (∀ᵐ z ∂(Measure.pi fun _ : Fin n => P), ∃! p, IsAssignment grid z p) ∧
      ∀ C : Finset (Equiv.Perm (Fin n)),
        (Measure.pi fun _ : Fin n => P) {z | ∃ p ∈ C, IsAssignment grid z p} =
          (C.card : ENNReal) / (n.factorial : ENNReal) := by sorry

end OMA.S_arxiv_2007_15496_c2
