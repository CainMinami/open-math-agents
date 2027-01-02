-- corrects: mo-406096
import Mathlib

namespace OMA.S_mo_406096_c2
open Filter ArithmeticFunction
open scoped ArithmeticFunction.sigma

noncomputable def I (a : ℕ) : ℝ := (σ 1 a : ℕ) / (a : ℝ)

noncomputable def B (p k n : ℕ) : ℝ :=
  (2 * p / ((p : ℝ) + 1)) * (I (p ^ k) / I p) ^ n

theorem main : ∀ p k m : ℕ, Nat.Prime p → p % 4 = 1 → k % 4 = 1 →
    Nat.Coprime p m → Odd (p ^ k * m ^ 2) → Nat.Perfect (p ^ k * m ^ 2) →
    (∀ n, I (m ^ 2) ≤ B p k n ∧ 2 * (p : ℝ) / (p + 1) ≤ B p k n) ∧
    (k = 1 → ∀ n, B p k n = I (m ^ 2)) ∧
    (1 < k → Tendsto (B p k) atTop atTop) := by sorry

end OMA.S_mo_406096_c2
