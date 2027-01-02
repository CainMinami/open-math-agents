-- corrects: mo-420110
import Mathlib

/-!
Projections in von Neumann algebra tensor product, https://mathoverflow.net/questions/420110
Credit: @pankajarm
Background result for the density argument in user473423's comment (projections span a
von Neumann algebra), in the finite-dimensional factor M = Mₙ(ℂ), where no closure is needed:
every Hermitian matrix is exactly a real combination of n pairwise orthogonal self-adjoint
projections summing to 1, with nonnegative coefficients when the matrix is positive
semidefinite (spectral theorem). The tensor product L∞[0,1] ⊗ M, w*-density and
increasing approximation of projections are not covered.
-/

namespace OMA.S_mo_420110_c2

open Matrix
open scoped ComplexOrder

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ), A.IsHermitian →
    ∃ (c : Fin n → ℝ) (P : Fin n → Matrix (Fin n) (Fin n) ℂ),
      (∀ i, P i * P i = P i ∧ star (P i) = P i) ∧
      (∀ i j, i ≠ j → P i * P j = 0) ∧
      ∑ i, P i = 1 ∧
      A = ∑ i, (c i : ℂ) • P i ∧
      (A.PosSemidef → ∀ i, 0 ≤ c i) := by
  sorry

end OMA.S_mo_420110_c2
