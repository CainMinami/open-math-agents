-- corrects: mo-92846
import Mathlib

/-!
# Two-dimensional skew blocks under pseudo-orthogonal congruence

Source: https://mathoverflow.net/questions/92846

We ask whether the proposed direct analogue holds for every indefinite signature,
including the Lorentz case p = 1. Blocks may use arbitrary disjoint coordinate
pairs of either sign pattern. This avoids imposing an order on blocks relative
to the positive and negative axes.
-/

namespace OMA.S_mo_92846_c2

/-- The diagonal form of signature (p, n - p). -/
def metric (n p : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun i => if i.val < p then 1 else -1

/-- For a skew matrix, at most one nonzero entry per row means that its
nonzero entries occur in disjoint pairs (i,j), (j,i) of opposite values.
Unused axes give zero blocks. -/
def skewBlocks {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  B.transpose = -B ∧
  ∀ i j k, B i j ≠ 0 → B i k ≠ 0 → j = k

theorem main : ∀ (n p : ℕ), 0 < p → p < n →
    ∀ A : Matrix (Fin n) (Fin n) ℝ, A.transpose = -A →
    ∃ O : Matrix (Fin n) (Fin n) ℝ,
      O.det = 1 ∧ O.transpose * metric n p * O = metric n p ∧
      skewBlocks (O * A * O.transpose) := by
  sorry

end OMA.S_mo_92846_c2
