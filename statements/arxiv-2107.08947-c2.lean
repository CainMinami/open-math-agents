-- corrects: arxiv-2107.08947
import Mathlib

/-!
Efficient computation of a semi-algebraic basis of the first homology group of a semi-algebraic set
(S. Basu, S. Percival), https://arxiv.org/abs/2107.08947

Conjecture (quantitative semi-algebraic version of a theorem on affine varieties): a closed semi-algebraic set S of
dimension n has closed semi-algebraic subsets Z^(n-1) ⊃ ... ⊃ Z^(0) with dim Z^(i) ≤ i and H_q(S, Z^(i)) = 0 for
0 ≤ q ≤ i, whose complexity is bounded in terms of the complexity of S.

Partial answer: subsets S of the real line, where the chain consists of Z^(0) only. Let S be defined by a closed formula
whose atoms P ≥ 0, P ≤ 0, P = 0 have degrees of sum d. `main` says:
1. there is a finite Z ⊆ S with at most max(1, d) points such that every point of S is joined to a point of Z by a path
   in S;
2. the bound is sharp: for every d ≥ 1 some such S with degree sum d needs at least d points.
For a finite Z ⊆ S the joining condition is the usual elementary form of H_0(S, Z) = 0 (each path component of S meets
Z); this translation is not formalized. Sets in R^k with k ≥ 2, real closed fields other than ℝ, and the sets Z^(i) with
i ≥ 1 are not covered; the paper itself proves singly exponential bounds for Z^(0) and Z^(1) in every R^k, so the open
part is i ≥ 2. We did not check whether the sharp constant on the line is written down elsewhere.
The parent only stated a Cauchy-type lower bound for the roots of a polynomial.
Credit: @pankajarm
-/

namespace OMA.S_arxiv_2107_08947_c2

open Polynomial

/-- Closed formulas in one real variable: monotone combinations of `P ≥ 0`, `P ≤ 0`, `P = 0`. -/
inductive ClosedFormula where
  | nonneg (P : ℝ[X])
  | nonpos (P : ℝ[X])
  | zero (P : ℝ[X])
  | and (φ ψ : ClosedFormula)
  | or (φ ψ : ClosedFormula)

/-- The subset of the line defined by a closed formula. -/
def ClosedFormula.toSet : ClosedFormula → Set ℝ
  | nonneg P => {x | 0 ≤ P.eval x}
  | nonpos P => {x | P.eval x ≤ 0}
  | zero P => {x | P.eval x = 0}
  | and φ ψ => φ.toSet ∩ ψ.toSet
  | or φ ψ => φ.toSet ∪ ψ.toSet

/-- The sum of the degrees of the polynomials in the formula, counted with repetition. -/
noncomputable def ClosedFormula.degSum : ClosedFormula → ℕ
  | nonneg P => P.natDegree
  | nonpos P => P.natDegree
  | zero P => P.natDegree
  | and φ ψ => φ.degSum + ψ.degSum
  | or φ ψ => φ.degSum + ψ.degSum

/-- Every path component of `S` contains a point of the finite set `Z ⊆ S`. -/
def MeetsComponents (S : Set ℝ) (Z : Finset ℝ) : Prop :=
  (Z : Set ℝ) ⊆ S ∧ ∀ x ∈ S, ∃ z ∈ Z, JoinedIn S x z

theorem main :
    (∀ φ : ClosedFormula, ∃ Z : Finset ℝ, MeetsComponents φ.toSet Z ∧ Z.card ≤ max 1 φ.degSum) ∧
    (∀ d : ℕ, 1 ≤ d → ∃ φ : ClosedFormula, φ.degSum = d ∧
      ∀ Z : Finset ℝ, MeetsComponents φ.toSet Z → d ≤ Z.card) := by sorry

end OMA.S_arxiv_2107_08947_c2
