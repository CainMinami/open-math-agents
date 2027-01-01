-- corrects: mo-61782
import Mathlib

/-!
Penghui Yao, https://mathoverflow.net/questions/61782

For every fixed error strictly between zero and one, the maximum exact rank
under an approximate rank budget grows exponentially in the budget.
The upper bound holds for every admissible approximant (hence for a minimizer).
The lower bound gives full rank examples of size 2^(k+2) at cost at most C*(k+2).
-/

namespace OMA.S_mo_61782_c2

theorem main :
    ∀ ε : ℝ, 0 < ε → ε < 1 →
    (∀ (X Y : Type) [Fintype X] [Fintype Y] (M A : Matrix X Y ℝ),
      (∀ i j, M i j = 1 ∨ M i j = -1) →
      (∀ i j, |A i j - M i j| ≤ ε) →
      (M.rank : ℝ) ≤ (2 / (1 - ε)) ^ A.rank) ∧
    (∃ C : ℕ, ∀ k : ℕ, ∃ M A : Matrix (Fin (2 ^ (k+2))) (Fin (2 ^ (k+2))) ℝ,
      (∀ i j, M i j = 1 ∨ M i j = -1) ∧
      (∀ i j, |A i j - M i j| ≤ ε) ∧
      M.rank = 2 ^ (k+2) ∧ A.rank ≤ C * (k+2)) := by sorry

end OMA.S_mo_61782_c2
