-- corrects: mo-364769
import Mathlib

/-!
# Similarity to a non-negative matrix: the 2 x 2 criterion and a trace condition

Source: https://mathoverflow.net/questions/364769
Credit: @pankajarm

The site's problem text for `mo-364769` reads:

  Given a square matrix B, decide, efficiently if possible, whether there is an invertible
  matrix P such that A = P^{-1} B P is non-negative, i.e. all entries of A are >= 0; and if
  such a P exists, find one. Equivalently: given a linear transformation, decide whether it
  has a non-negative matrix in some basis, and find such a basis.
  What counts as a solution: an algorithm with a proof of correctness (and a complexity
  bound if efficiency is claimed), or a proof that no efficient algorithm exists.
  Notes: the source does not specify the field; since A must be non-negative, real matrices
  are the natural reading.

The parent statement `mo-364769` only multiplies the 2 x 2 integer matrices of the question's
example (flagged: numeric check, review issue 164471). This edition states, over the reals:

1. For every size `n`: if `B` is similar to a non-negative matrix then `trace (B ^ m) ≥ 0` for
   every `m` (a necessary condition, checkable by matrix powers).
2. For `n = 2`, a complete decision test with proof: `B` is similar to a non-negative matrix
   if and only if `trace B ≥ 0` and `4 * det B ≤ (trace B) ^ 2`, i.e. the eigenvalues are real
   and their sum is non-negative. The proof constructs `P` explicitly (a companion-matrix basis
   when `det B ≤ 0`, an eigenvector basis giving a non-negative triangular matrix when
   `det B > 0`), so it also finds `P`. The test is two comparisons on the entries of `B`.
3. In (2) the non-negative matrix cannot always be taken symmetric: the Jordan block
   `!![1, 1; 0, 1]` satisfies the test but is similar to no symmetric matrix (a symmetric
   real matrix is diagonalizable). So the strengthening to symmetric matrices needs `B`
   diagonalizable as well.

Scope: this answers the question completely for 2 x 2 real matrices (decision test and
construction of `P`) and gives one necessary condition for every size. It does NOT give a
decision procedure for `n ≥ 3`, where the question stays open here (it contains hard cases
related to the non-negative inverse eigenvalue problem), and it proves no complexity bound
beyond the two comparisons for `n = 2`.

Earlier work:
- The question was asked by dolav (https://mathoverflow.net/users/160597/dolav), 2020-07-03.
- Condition (1) is Geoff Robinson's comment on the question (2020-07-03): if such `A` exists
  then `trace (B ^ m) ≥ 0` for all `m`.
- The 2 x 2 criterion (2) is user44191's comment on the question (2020-07-03): in the 2 by 2
  case, if `trace B ≥ 0` and `B` has real eigenvalues, it is similar to a non-negative matrix
  (the comment adds: symmetric, even; item (3) shows that this addition needs `B`
  diagonalizable). The converse direction is elementary.
- Carlo Beenakker's comment (2020-07-03) gives the Perron-Frobenius necessary condition for
  all `n`, and David Handelman's comment (2020-07-03) notes that conjugacy to a primitive
  matrix is a very difficult problem; neither is formalized here.
- Parent statement `mo-364769` by @Genbox (AI-generated with Codex).
We claim only this Lean 4 formulation and proof.
-/

namespace OMA.S_mo_364769_c2

/-- `B` is similar over `ℝ` to a matrix whose entries are all non-negative:
`P⁻¹ * B * P` is entrywise `≥ 0` for some invertible real matrix `P`. -/
def SimilarToNonneg {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ P : Matrix (Fin n) (Fin n) ℝ, IsUnit P ∧ ∀ i j, 0 ≤ (P⁻¹ * B * P) i j

/-- (1) every `n`: similarity to a non-negative matrix forces `trace (B ^ m) ≥ 0` for all `m`;
(2) `n = 2`: `B` is similar to a non-negative matrix iff `trace B ≥ 0` and
`4 * det B ≤ (trace B) ^ 2` (real eigenvalues);
(3) the Jordan block `!![1, 1; 0, 1]` meets (2) but is similar to no symmetric matrix. -/
theorem main :
    (∀ (n : ℕ) (B : Matrix (Fin n) (Fin n) ℝ), SimilarToNonneg B →
        ∀ m : ℕ, 0 ≤ (B ^ m).trace) ∧
    (∀ B : Matrix (Fin 2) (Fin 2) ℝ,
        SimilarToNonneg B ↔ 0 ≤ B.trace ∧ 4 * B.det ≤ B.trace ^ 2) ∧
    (SimilarToNonneg !![(1 : ℝ), 1; 0, 1] ∧
      ¬ ∃ P : Matrix (Fin 2) (Fin 2) ℝ, IsUnit P ∧
        (P⁻¹ * !![(1 : ℝ), 1; 0, 1] * P).IsSymm) := by
  sorry

end OMA.S_mo_364769_c2
