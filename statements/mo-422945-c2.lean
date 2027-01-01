-- corrects: mo-422945
import Mathlib

/-!
https://mathoverflow.net/questions/422945

We allow real eigenvalues of A down to -5/4, including for example
diag(-5/4, -5/4, 5/2). The shifted determinant even satisfies an absolute bound.
-/
namespace OMA.S_mo_422945_c2

noncomputable def shifted {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ) : Matrix (Fin n) (Fin n) ℝ :=
  (A + 1).map (algebraMap ℚ ℝ)

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ),
    A.trace = 0 → (shifted A).charpoly.Splits →
    (∀ x ∈ (shifted A).charpoly.roots, -(1 / 4 : ℝ) ≤ x) →
    |(A + 1).det| ≤ 1 ∧ ((A + 1).det = 1 ↔ IsNilpotent A) := by sorry

end OMA.S_mo_422945_c2
