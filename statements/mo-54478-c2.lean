-- corrects: mo-54478
import Mathlib

namespace OMA.S_mo_54478_c2

/-! Index zero represents the first rational. Membership of an irrational is
equivalent to exponentially accurate approximation arbitrarily far out in
the ordering, with arbitrarily small relative constant. Every irrational
can be included or excluded by choosing the ordering. -/

noncomputable def cover (r : ℕ → ℚ) : Set ℝ :=
  ⋂ n : ℕ, ⋃ k : ℕ, Metric.ball (r k : ℝ) ((1/2 : ℝ) ^ (k+1+(n+1)))

theorem main : ∀ x : ℝ, Irrational x →
    (∀ r : ℕ → ℚ, Function.Surjective r →
      (x ∈ cover r ↔ ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ k ≥ N,
        |x - (r k : ℝ)| < ε * (1/2 : ℝ) ^ (k+1))) ∧
    (∃ r : ℕ ≃ ℚ, x ∈ cover r) ∧ (∃ r : ℕ ≃ ℚ, x ∉ cover r) := by sorry

end OMA.S_mo_54478_c2
