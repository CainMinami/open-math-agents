-- corrects: mo-444265
import Mathlib

/-!
For each nonempty finite configuration, test infeasibility of a linear system.
Its matrix is the sum of the difference kernel and its transpose. The strict
inequalities can all be given unit margins by rescaling a feasible vector.
Testing every configuration includes testing all principal submatrices.
-/

namespace OMA.S_mo_444265_c2

theorem main : ∀ f : ℝ → ℝ,
    (∀ (n : ℕ) (x c : Fin n → ℝ), (∀ i, 0 ≤ c i) →
      0 ≤ ∑ i, ∑ j, c i * c j * f (x i - x j)) ↔
    (∀ (n : ℕ) (_ : 0 < n) (x : Fin n → ℝ),
      ¬ ∃ w : Fin n → ℝ, (∀ i, 0 < w i) ∧
        ∀ i, ∑ j, (f (x i - x j) + f (x j - x i)) * w j < 0) := by sorry

end OMA.S_mo_444265_c2
