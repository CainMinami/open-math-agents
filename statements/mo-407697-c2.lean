-- corrects: mo-407697
import Mathlib

/-!
Is there an effective genus theory for indefinite quadratic forms?, https://mathoverflow.net/questions/407697
Credit: @pankajarm
For the diagonal binary forms `x² - d y²` (`d > 0` not a square), a family inside the signature (1,1) case, for which
the question mentions Pell's equation: there is an integer solution `x₁² - d y₁² = 1`, `y₁ > 0`, such that, with
`g = [[x₁, d y₁], [y₁, x₁]]` and `R = diag(1, -1)`, an integer matrix `M` satisfies `Mᵀ Q M = Q` (`Q = diag(1, -d)`)
if and only if `M = ± gⁿ Rᵏ` for some `n ∈ ℤ`, `k ∈ {0,1}`; and `gⁿ ≠ ±1` for every `n ≠ 0`, so `g` has infinite order.
This is a partial answer: it gives a generating set (`-1`, `g`, `R`) of the integral automorphism group for these
binary forms only, and only as an existence statement; an algorithm to compute `g`, other binary forms, general
signatures `(p, q)`, and isomorphism testing between forms are not covered.
-/

namespace OMA.S_mo_407697_c2

open Matrix

/-- Gram matrix of the form `x² - d y²`. -/
def Q (d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -d]

/-- The reflection `(x, y) ↦ (x, -y)`. -/
def R : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; 0, -1]

theorem main : ∀ d : ℤ, 0 < d → ¬ IsSquare d →
    ∃ (x₁ y₁ : ℤ) (g : GL (Fin 2) ℤ), x₁ ^ 2 - d * y₁ ^ 2 = 1 ∧ 0 < y₁ ∧
      (g : Matrix (Fin 2) (Fin 2) ℤ) = !![x₁, d * y₁; y₁, x₁] ∧
      (∀ n : ℤ, n ≠ 0 → g ^ n ≠ 1 ∧ g ^ n ≠ -1) ∧
      ∀ M : Matrix (Fin 2) (Fin 2) ℤ, Mᵀ * Q d * M = Q d ↔
        ∃ (n : ℤ) (ε : ℤ) (k : ℕ), (ε = 1 ∨ ε = -1) ∧ k < 2 ∧
          M = ε • ((g ^ n : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) * R ^ k := by
  sorry

end OMA.S_mo_407697_c2
