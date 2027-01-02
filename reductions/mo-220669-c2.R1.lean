import OMAStatements.S_mo_220669_c2

-- Reduction mo-220669-c2.R1 of Avoiding Chinese Remainder Theorem
-- Credit: @adavidzh

namespace OMA.R_mo_220669_c2_R1
open OMA.S_mo_220669_c2
open Finset

/-- First half. -/
def H1 : Prop :=
  ∀ (α : ℝ), α < 0 → 2 < α → ∃ d : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (N M k : ℕ) (p a q r : Fin k → ℕ),
      0 < N → 0 < M → (M : ℝ) < Real.logb 2 N →
      (k : ℝ) < (Real.logb 2 N) ^ (1 / α) →
      (∀ i, Nat.Prime (p i)) → Function.Injective p →
      (∀ i, (p i : ℝ) < Real.logb 2 N) →
      (∀ i, q i = p i ^ a i) → N < volume q →
      (∀ i, r i = N % q i) →
      ∃ b : ℕ, IsLeast {t | stopAt d p q r t} b ∧
        answer d b M p q r = N % M ∧ avoids d b M N p q r ∧
        ((execution d b M p q r).map Gate.eval).getLast? = some ((N % M : ℕ) : ℤ) ∧
        ((execution d b M p q r).length : ℝ) ≤ C * (Real.logb 2 N) ^ (1 / α)

/-- Second half. -/
def H2 : Prop :=
  ∀ (α : ℝ), ¬ (α < 0) → 2 < α → ∃ d : ℕ, ∃ C : ℝ, 0 < C ∧
    ∀ (N M k : ℕ) (p a q r : Fin k → ℕ),
      0 < N → 0 < M → (M : ℝ) < Real.logb 2 N →
      (k : ℝ) < (Real.logb 2 N) ^ (1 / α) →
      (∀ i, Nat.Prime (p i)) → Function.Injective p →
      (∀ i, (p i : ℝ) < Real.logb 2 N) →
      (∀ i, q i = p i ^ a i) → N < volume q →
      (∀ i, r i = N % q i) →
      ∃ b : ℕ, IsLeast {t | stopAt d p q r t} b ∧
        answer d b M p q r = N % M ∧ avoids d b M N p q r ∧
        ((execution d b M p q r).map Gate.eval).getLast? = some ((N % M : ℕ) : ℤ) ∧
        ((execution d b M p q r).length : ℝ) ≤ C * (Real.logb 2 N) ^ (1 / α)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_220669_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro α
  by_cases hc : α < 0
  · exact @h1 α hc
  · exact @h2 α hc

end OMA.R_mo_220669_c2_R1
