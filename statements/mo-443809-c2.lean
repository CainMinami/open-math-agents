-- corrects: mo-443809
import Mathlib

/-!
efficient numerical algorithm for matrix determinant, https://mathoverflow.net/questions/443809
Credit: @pankajarm
Background result: when the series of the question is valid, and which rescalings make it valid. `main` proves, for complex
n × n matrices: (1) if all eigenvalues of I - A have absolute value < 1, the series of Tr((I - A)^k)/k over k ≥ 1
converges and det A = exp(-sum); (2) some multiple cA satisfies this condition if and only if the eigenvalues of A lie in
an open half-plane with 0 on its boundary (so not for eigenvalues ±1, ±i, the example in fedja's comment); (3) for A
positive definite and n ≥ 1, c = 1/Tr A works, which gives det A = (Tr A)^n exp(-∑ Tr((I - A/Tr A)^k)/k).
The running time and numerical stability asked about in the question are not addressed.
-/

namespace OMA.S_mo_443809_c2

open scoped ComplexOrder

/-- The term of index `k + 1` of the series of the question, `Tr((I - A)^(k+1)) / (k+1)`. -/
noncomputable def term {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (k : ℕ) : ℂ :=
  ((1 - A) ^ (k + 1)).trace / ((k : ℂ) + 1)

/-- All eigenvalues of `I - A` lie in the open unit disc. -/
def Good {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) : Prop := ∀ μ ∈ spectrum ℂ (1 - A), ‖μ‖ < 1

theorem main : ∀ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℂ),
    (Good A → Summable (term A) ∧ A.det = Complex.exp (-∑' k, term A k)) ∧
    ((∃ c : ℂ, Good (c • A)) ↔ ∃ w : ℂ, ∀ μ ∈ spectrum ℂ A, 0 < (w * μ).re) ∧
    ((∀ μ ∈ ({1, -1, Complex.I, -Complex.I} : Set ℂ), μ ∈ spectrum ℂ A) → ¬ ∃ c : ℂ, Good (c • A)) ∧
    (0 < n → A.PosDef → Good (A.trace⁻¹ • A) ∧ Summable (term (A.trace⁻¹ • A)) ∧
      A.det = A.trace ^ n * Complex.exp (-∑' k, term (A.trace⁻¹ • A) k)) := by sorry

end OMA.S_mo_443809_c2
