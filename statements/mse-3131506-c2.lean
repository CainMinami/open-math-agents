-- corrects: mse-3131506
import Mathlib

/-!
MSE 3131506 asks for other open problems imposing necessary restrictions
on prime gaps. We give exact criteria for both problems in the bounty
answer: Andrica's conjecture and the vanishing square-root difference
problem. Limits are expressed uniformly over consecutive primes with
lower endpoint tending to infinity. Neither conjecture is assumed true.
-/

namespace OMA.S_mse_3131506_c2

def Consecutive (p q : ℕ) : Prop :=
  p.Prime ∧ q.Prime ∧ p < q ∧ ∀ r : ℕ, p < r → r < q → ¬ r.Prime

def Andrica : Prop :=
  ∀ p q : ℕ, Consecutive p q → Real.sqrt q - Real.sqrt p < 1

def Vanishing : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p q : ℕ, N ≤ p → Consecutive p q →
    |Real.sqrt q - Real.sqrt p| < ε

theorem main :
    (Andrica ↔ ∀ p q : ℕ, Consecutive p q → (q - p - 1)^2 < 4*p) ∧
    (Vanishing ↔ ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p q : ℕ, N ≤ p →
      Consecutive p q → (q : ℝ) - p < ε * Real.sqrt p) := by sorry

end OMA.S_mse_3131506_c2
