-- corrects: mo-130128
import Mathlib

/-!
MathOverflow 130128, Laurent Lessard. A multiblock factor analysis model.
Each independent scalar common source has a nonzero loading in at least
two blocks, possibly just a pair. On every participating block its loading
is thus a full-column-rank one-column matrix. The stacked common loadings
are jointly independent. Requiring all sources to participate in every
block with jointly independent columns there would exclude even three
negatively correlated scalars. Private factors remain square and invertible.
The last two identities are the diagonal and off-diagonal blocks of the Gram
factorization. The construction also works without diagonal normalization.
-/

namespace OMA.S_mo_130128_c2

open Matrix

theorem main :
    ∀ (n : ℕ) (d : Fin n → ℕ)
      (A : Matrix (Σ i, Fin (d i)) (Σ i, Fin (d i)) ℝ), A.PosDef →
    ∃ (s : Finset (Σ i, Fin (d i)))
      (M : Matrix (Σ i, Fin (d i)) ↥s ℝ)
      (N : ∀ i, Matrix (Fin (d i)) (Fin (d i)) ℝ),
      LinearIndependent ℝ M.col ∧
      (∀ k, ∃ i j, i ≠ j ∧ ∃ (x : Fin (d i)) (y : Fin (d j)),
        M ⟨i,x⟩ k ≠ 0 ∧ M ⟨j,y⟩ k ≠ 0) ∧
      (∀ i, IsUnit (N i)) ∧
      (∀ i x y, A ⟨i,x⟩ ⟨i,y⟩ =
        (M * Mᵀ) ⟨i,x⟩ ⟨i,y⟩ + (N i * (N i)ᵀ) x y) ∧
      (∀ i j, i ≠ j → ∀ x y, A ⟨i,x⟩ ⟨j,y⟩ =
        (M * Mᵀ) ⟨i,x⟩ ⟨j,y⟩) := by sorry

end OMA.S_mo_130128_c2
