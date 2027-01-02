-- corrects: mo-275697
import Mathlib

/-!
Eigendecomposition of the Hadamard product of a rank one symmetric matrix and a positive definite symmetric matrix,
https://mathoverflow.net/questions/275697
Credit: @pankajarm
For real positive definite `Y` and a vector `x`, with `X = Y ∘ xxᵀ`: `X = D Y D` for `D = diag x` (Federico
Poloni's comment), `X` is positive semidefinite, `X` is positive definite iff every `x i ≠ 0`, and
`det X = (∏ x i)² det Y`. Also: the spectrum of `X` is not a function of `Λ` and `x` alone (2×2 example with
`Λ = diag(1,3)`, `x = (1,0)` and two orthogonal `U` giving different traces). Partial answer: no formula or
`O(n²)` algorithm for `V, Φ` from `U, Λ` is given.
-/

namespace OMA.S_mo_275697_c2

open Matrix

theorem main :
    (∀ (n : ℕ) (Y : Matrix (Fin n) (Fin n) ℝ) (x : Fin n → ℝ), Y.PosDef →
      let X := Y ⊙ (fun i j => x i * x j)
      X = diagonal x * Y * diagonal x ∧ X.PosSemidef ∧ (X.PosDef ↔ ∀ i, x i ≠ 0) ∧
        X.det = (∏ i, x i) ^ 2 * Y.det) ∧
    (∃ U₁ U₂ : Matrix (Fin 2) (Fin 2) ℝ, U₁ᵀ * U₁ = 1 ∧ U₂ᵀ * U₂ = 1 ∧
      ((U₁ * diagonal ![1, 3] * U₁ᵀ) ⊙ (fun i j => ![1, 0] i * ![1, 0] j)).trace ≠
        ((U₂ * diagonal ![1, 3] * U₂ᵀ) ⊙ (fun i j => ![(1 : ℝ), 0] i * ![(1 : ℝ), 0] j)).trace) := by
  sorry

end OMA.S_mo_275697_c2
