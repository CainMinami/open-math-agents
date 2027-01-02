-- corrects: arxiv-1809.08639
import Mathlib

/-!
Classification theorem for strong triangle blocking arrangements, https://arxiv.org/abs/1809.08639
(L. Milićević)

Question (Conjecture 5 of the paper, "an extremal variant of the blocking points problem"): "Suppose
that P is a set of n points in the plane in general position, and let B be a set of blocking points
for P. If |B| = n, then P ∪ B lie on a cubic curve." In the paper a point x blocks a line l if x ∈ l,
the blocking points are different from the points of P, and B blocks P if every line through two points of P
contains a point of B.

Partial answer. `main` proves the conjecture for every n ≤ 5. The case n ≤ 4 is a dimension count
(at most 8 points against 10 coefficients). The case n = 5 is not: 10 points are in general on no
cubic. There each blocker must be the intersection point of two disjoint lines, one blocker for each vertex of a
suitably labelled pentagon (the side and the diagonal that are opposite to this vertex), and an explicit
combination of five products of three lines vanishes on all ten points. What is left: the merged disproof of the
parent statement gives 6 + 6 points on no cubic, so with this definition of blocking the statement fails at n = 6;
n ≥ 7 is not treated here. If blockers were required to lie on the segments between the points, the hypothesis
would be stronger and the case n ≤ 5 would still apply, but without content for n ≥ 4: then at least 2n - 3 > n
blockers are needed.

We did not check whether the case n = 5 is in the literature. The parent statement asserted the
conjecture for all n. A cubic curve is the zero set of a nonzero polynomial of degree at most 3.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_1809_08639_c2

abbrev Point := ℝ × ℝ

/-- The three points lie on one line. -/
def aligned (p q r : Point) : Prop :=
  (q.1 - p.1) * (r.2 - p.2) = (q.2 - p.2) * (r.1 - p.1)

/-- The polynomial of degree at most three in two variables with coefficient vector `c`. -/
def cubicEval (c : Fin 10 → ℝ) (p : Point) : ℝ :=
  c 0 + c 1 * p.1 + c 2 * p.2 + c 3 * p.1 ^ 2 + c 4 * p.1 * p.2 + c 5 * p.2 ^ 2 +
    c 6 * p.1 ^ 3 + c 7 * p.1 ^ 2 * p.2 + c 8 * p.1 * p.2 ^ 2 + c 9 * p.2 ^ 3

/-- No three of the points are on a line. -/
def GeneralPosition {n : ℕ} (P : Fin n → Point) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ¬ aligned (P i) (P j) (P k)

/-- Every line through two points of `P` contains a point of `B`. -/
def Blocks {n : ℕ} (B P : Fin n → Point) : Prop :=
  ∀ i j, i ≠ j → ∃ k, aligned (P i) (P j) (B k)

theorem main : ∀ (n : ℕ), n ≤ 5 → ∀ P B : Fin n → Point,
    Function.Injective P → Function.Injective B → (∀ i j, P i ≠ B j) →
    GeneralPosition P → Blocks B P →
    ∃ c : Fin 10 → ℝ, c ≠ 0 ∧ (∀ i, cubicEval c (P i) = 0) ∧ (∀ j, cubicEval c (B j) = 0) := by sorry

end OMA.S_arxiv_1809_08639_c2
