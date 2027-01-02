-- corrects: arxiv-2003.08703
import Mathlib

/-!
# The icosian Gram matrix is totally positive definite and unimodular

Source: https://arxiv.org/abs/2003.08703
Credit: @pankajarm; Neil Dummigan and Dan Fretwell, whose icosian Gram matrix (proof of Lemma 6.2) is used.

Background result for the genus studied in the paper. For every real root `τ` of `τ² = τ + 1`
(so at both real embeddings of `ℚ(√5)`), the icosian Gram matrix has determinant 1, diagonal 2,
and is positive definite, and the same holds for the orthogonal sum of three copies (rank 12).
So these are the invariants of a totally positive definite even unimodular form, as for the
lattices in the genus. The Arthur parameters, the class number and the eigenforms are not covered.
-/

namespace OMA.S_arxiv_2003_08703_c2

/-- The Gram matrix of the icosian basis, with `τ` the golden ratio or its conjugate. -/
def gram (τ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![2, 0, τ, 1 - τ;
     0, 2, τ - 1, τ;
     τ, τ - 1, 2, 0;
     1 - τ, τ, 0, 2]

/-- The orthogonal sum of three copies of the icosian Gram matrix, of rank 12. -/
def gram12 (τ : ℝ) : Matrix (Fin 4 × Fin 3) (Fin 4 × Fin 3) ℝ :=
  Matrix.blockDiagonal (fun _ : Fin 3 => gram τ)

theorem main : ∀ τ : ℝ, τ ^ 2 = τ + 1 →
    (gram τ).transpose = gram τ ∧ (∀ i, gram τ i i = 2) ∧ (gram τ).det = 1 ∧
      (∀ x : Fin 4 → ℝ, x ≠ 0 → 0 < dotProduct x ((gram τ).mulVec x)) ∧
      (gram12 τ).det = 1 ∧
      (∀ x : Fin 4 × Fin 3 → ℝ, x ≠ 0 → 0 < dotProduct x ((gram12 τ).mulVec x)) := by
  sorry

end OMA.S_arxiv_2003_08703_c2
