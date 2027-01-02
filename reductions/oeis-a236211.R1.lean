import OMAStatements.S_oeis_a236211

-- Reduction oeis-a236211.R1 of A236211: Numbers c > 0 for which there exist integers a > 1 and b > 1 such that the equation a^x - b^y = c has two solutions in positive in
-- Credit: @adavidzh

namespace OMA.R_oeis_a236211_R1
open OMA.S_oeis_a236211

/-- First half. -/
def H1 : Prop :=
  ∀ (a b c : ℕ), a % 2 = 0 → 1 < a → 1 < b → 0 < c → (a, b, c) ∉ exceptions →
    ∀ x y x' y' : ℕ, 0 < x → 0 < y → 0 < x' → 0 < y' →
      (a : ℤ) ^ x - (b : ℤ) ^ y = c → (a : ℤ) ^ x' - (b : ℤ) ^ y' = c → x = x' ∧ y = y'

/-- Second half. -/
def H2 : Prop :=
  ∀ (a b c : ℕ), a % 2 ≠ 0 → 1 < a → 1 < b → 0 < c → (a, b, c) ∉ exceptions →
    ∀ x y x' y' : ℕ, 0 < x → 0 < y → 0 < x' → 0 < y' →
      (a : ℤ) ^ x - (b : ℤ) ^ y = c → (a : ℤ) ^ x' - (b : ℤ) ^ y' = c → x = x' ∧ y = y'

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a236211.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro a b c
  by_cases hc : a % 2 = 0
  · exact @h1 a b c hc
  · exact @h2 a b c hc

end OMA.R_oeis_a236211_R1
