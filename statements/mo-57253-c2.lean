-- corrects: mo-57253
import Mathlib

namespace OMA.S_mo_57253_c2

open Matrix Polynomial
open scoped ComplexOrder

/-!
For Hermitian PSD matrices (including real symmetric PSD matrices viewed over ℂ),
the original eigenvalues and the overlap of two row-deleted eigenvector frames
give the entire characteristic polynomial, including multiplicities.
The spectral disk bound uses only the original spectrum.
-/
theorem main :
    ∀ (n : ℕ) (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ) (h : M.PosSemidef)
      (i j : Fin (n + 2)),
    let U : Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ := h.isHermitian.eigenvectorUnitary
    let D := diagonal (RCLike.ofReal (K := ℂ) ∘ h.isHermitian.eigenvalues)
    let B := M.submatrix j.succAbove i.succAbove
    X * B.charpoly =
      (D * ((U.submatrix i.succAbove id)ᴴ * U.submatrix j.succAbove id)).charpoly ∧
    ∃ r : ℝ, IsGreatest (spectrum ℝ M) r ∧ ∀ z ∈ spectrum ℂ B, ‖z‖ ≤ r := by
  sorry

end OMA.S_mo_57253_c2
