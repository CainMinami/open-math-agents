-- corrects: mo-507547
import Mathlib

/-!
Five integers which sum in pairs to squares, https://mathoverflow.net/questions/507547
Credit: @pankajarm
Background result for the question's 3- and 4-element cases (Stanley Yao Xiao's inversion):
three integers have all pairwise sums square iff they come from integers `n₁₂, n₂₃, n₁₃` with
`n₁₂² + n₂₃² + n₁₃²` even by the question's formulas (so "not all odd" should read "an even
number odd"), and given `n_ij` there are `a₁,…,a₄` with `a_i + a_j = n_ij²` iff
`n₁₂² + n₃₄² = n₁₃² + n₂₄² = n₁₄² + n₂₃²` and `n₁₂² + n₁₃² + n₂₃²` is even.
The parametrization of 5-element sets, which is what is asked, is not covered.
-/

namespace OMA.S_mo_507547_c2

theorem main :
    (∀ x₁ x₂ x₃ : ℤ,
      (IsSquare (x₁ + x₂) ∧ IsSquare (x₂ + x₃) ∧ IsSquare (x₁ + x₃)) ↔
        ∃ n₁₂ n₂₃ n₁₃ : ℤ, Even (n₁₂ ^ 2 + n₂₃ ^ 2 + n₁₃ ^ 2) ∧
          2 * x₁ = n₁₂ ^ 2 - n₂₃ ^ 2 + n₁₃ ^ 2 ∧
          2 * x₂ = n₁₂ ^ 2 + n₂₃ ^ 2 - n₁₃ ^ 2 ∧
          2 * x₃ = -n₁₂ ^ 2 + n₂₃ ^ 2 + n₁₃ ^ 2) ∧
    (∀ n₁₂ n₁₃ n₁₄ n₂₃ n₂₄ n₃₄ : ℤ,
      (∃ a₁ a₂ a₃ a₄ : ℤ, a₁ + a₂ = n₁₂ ^ 2 ∧ a₁ + a₃ = n₁₃ ^ 2 ∧ a₁ + a₄ = n₁₄ ^ 2 ∧
          a₂ + a₃ = n₂₃ ^ 2 ∧ a₂ + a₄ = n₂₄ ^ 2 ∧ a₃ + a₄ = n₃₄ ^ 2) ↔
        (n₁₂ ^ 2 + n₃₄ ^ 2 = n₁₃ ^ 2 + n₂₄ ^ 2 ∧ n₁₃ ^ 2 + n₂₄ ^ 2 = n₁₄ ^ 2 + n₂₃ ^ 2 ∧
          Even (n₁₂ ^ 2 + n₁₃ ^ 2 + n₂₃ ^ 2))) := by sorry

end OMA.S_mo_507547_c2
