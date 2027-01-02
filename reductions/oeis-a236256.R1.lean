import OMAStatements.S_oeis_a236256

-- Reduction oeis-a236256.R1 of A236256: a(n) = |{0 < k < n: m = phi(k) + phi(n-k)/4 is an integer with C(2*m, m) - prime(m) prime}|, where C(2*m, m) = (2*m)!/(m!)^2.
-- Credit: @adavidzh

namespace OMA.R_oeis_a236256_R1
open OMA.S_oeis_a236256

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 410 < n → 0 < a n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 410 < n → 0 < a n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a236256.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a236256_R1
