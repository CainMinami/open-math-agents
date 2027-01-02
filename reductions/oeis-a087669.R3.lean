import OMAStatements.S_oeis_a087669

-- Reduction oeis-a087669.R3 of A087669: The smallest index m such that b(m) is an integer, where b(0)=(2n+1)/n and b(k+1)=b(k)*floor(b(k)) for k>=0.
-- Credit: @adavidzh

namespace OMA.R_oeis_a087669_R3
open OMA.S_oeis_a087669

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → ∃ m : ℕ, (f^[m] ((2 * n + 1 : ℚ) / n)).den = 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → ∃ m : ℕ, (f^[m] ((2 * n + 1 : ℚ) / n)).den = 1

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a087669.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a087669_R3
