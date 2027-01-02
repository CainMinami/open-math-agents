-- corrects: mo-285544
import Mathlib

/-!
MathOverflow 285544. A parametrization by partial rows and independent linear systems.

Choose arbitrary rows A i for i > 0 (A's row zero is unused). For each column c
of Y solve the linear equations A i · y = δᵢ꜀ for all i > 0. For c > 0 also
prescribe the coordinates A c j * y j = M c j * M⁻¹ j c for every j.
For c = 0 take any nonzero vector in the common kernel. Discard choices of
rows for which a system is inconsistent. Every such Y is automatically
invertible and yields the solution Y⁻¹, with no further tests.
Using values of Fin indices also covers the empty matrix.
-/

namespace OMA.S_mo_285544_c2

theorem main :
    ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ), IsUnit M.det →
    ∀ N : Matrix (Fin n) (Fin n) ℝ,
    (IsUnit N.det ∧ ∀ i j, M i j * M⁻¹ j i = N i j * N⁻¹ j i) ↔
    ∃ A Y : Matrix (Fin n) (Fin n) ℝ,
      (∀ i, i.val ≠ 0 → ∀ c, (A * Y) i c = (1 : Matrix (Fin n) (Fin n) ℝ) i c) ∧
      (∀ c, c.val ≠ 0 → ∀ j, A c j * Y j c = M c j * M⁻¹ j c) ∧
      (∀ c, c.val = 0 → ∃ j, Y j c ≠ 0) ∧
      N = Y⁻¹ := by
  sorry

end OMA.S_mo_285544_c2
