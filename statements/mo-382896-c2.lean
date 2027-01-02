-- corrects: mo-382896
import Mathlib

/-!
On the stabilizer in GL(2, ℤ) of a real quadratic irrationality, https://mathoverflow.net/questions/382896
Credit: @pankajarm
Background result (the question asks for an attribution, which no theorem can give). It proves the
form of the correspondence in Will Jagy's answer, classical since Gauss (Disquisitiones
Arithmeticae, Section V): for a primitive integral binary quadratic form ax² + bxy + cy² with Hessian
H = [[2a, b], [b, 2c]] and Δ = b² - 4ac, an integer matrix P = [[p, q], [r, s]] with det P = 1
satisfies Pᵀ H P = H exactly when there are integers τ, σ with τ² - Δσ² = 4 and
p = (τ - bσ)/2, q = -cσ, r = aσ, s = (τ + bσ)/2. Only the determinant 1 part is covered.
-/

namespace OMA.S_mo_382896_c2

theorem main : ∀ a b c : ℤ, Int.gcd a (Int.gcd b c) = 1 → ∀ P : Matrix (Fin 2) (Fin 2) ℤ,
    P.det = 1 →
    (P.transpose * !![2 * a, b; b, 2 * c] * P = !![2 * a, b; b, 2 * c] ↔
      ∃ τ σ : ℤ, τ ^ 2 - (b ^ 2 - 4 * a * c) * σ ^ 2 = 4 ∧ 2 * P 0 0 = τ - b * σ ∧
        P 0 1 = -(c * σ) ∧ P 1 0 = a * σ ∧ 2 * P 1 1 = τ + b * σ) := by sorry

end OMA.S_mo_382896_c2
