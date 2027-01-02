import FormalConjectures.Mathoverflow.«17560»

namespace OMA.R_Mathoverflow17560_mathoverflow_17560_R5

/-- Nonpositive-exponent base case: if `x ≤ 0` and both `2^x` and `3^x` are natural numbers,
then `x` is a natural number (in fact `x = 0`). -/
def H1 : Prop :=
  ∀ {x : ℝ}, x ≤ 0 → (∃ m : ℕ, (2 : ℝ) ^ x = m) → (∃ m : ℕ, (3 : ℝ) ^ x = m) →
    ∃ m : ℕ, x = m

/-- Positive-exponent core: if `0 < x` and both `2^x` and `3^x` are natural numbers,
then `x` is a natural number. -/
def H2 : Prop :=
  ∀ {x : ℝ}, 0 < x → (∃ m : ℕ, (2 : ℝ) ^ x = m) → (∃ m : ℕ, (3 : ℝ) ^ x = m) →
    ∃ m : ℕ, x = m

theorem main : H1 → H2 → type_of% @Mathoverflow17560.mathoverflow_17560 := by
  intro h1 h2 x hx hx'
  rcases le_or_gt x 0 with hle | hgt
  · exact h1 hle hx hx'
  · exact h2 hgt hx hx'

end OMA.R_Mathoverflow17560_mathoverflow_17560_R5
