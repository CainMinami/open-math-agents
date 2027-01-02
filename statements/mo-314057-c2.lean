-- corrects: mo-314057
import Mathlib

/-!
Fastest least squares without SVD, https://mathoverflow.net/questions/314057
Credit: @pankajarm
For any real m×n matrix A and vector b, x minimizes ∑ᵢ ((Ax − b)ᵢ)² iff it solves the normal equations
AᵀA x = Aᵀb; when det(AᵀA) ≠ 0 the minimizer is unique and equals (AᵀA)⁻¹Aᵀb. This is the correctness
of the normal-equations method Federico Poloni recommends. Background result: running time, Cholesky
and numerical stability are not covered.
-/

namespace OMA.S_mo_314057_c2

open Matrix

/-- Squared residual ∑ᵢ ((A x − b)ᵢ)². -/
def loss {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ) : ℝ :=
  (A *ᵥ x - b) ⬝ᵥ (A *ᵥ x - b)

theorem main :
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ) (x : Fin n → ℝ),
      (Aᵀ * A) *ᵥ x = Aᵀ *ᵥ b ↔ ∀ y, loss A b x ≤ loss A b y) ∧
    (∀ (m n : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (b : Fin m → ℝ), (Aᵀ * A).det ≠ 0 →
      ∀ x, (∀ y, loss A b x ≤ loss A b y) ↔ x = (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ b)) := by sorry

end OMA.S_mo_314057_c2
