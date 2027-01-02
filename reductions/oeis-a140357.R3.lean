import OMAStatements.S_oeis_a140357

-- Reduction oeis-a140357.R3 of A140357: a(1)=1; a(n)=floor(4*a(n-1)*(n-a(n-1)) / n) for n > 1.
-- Credit: @adavidzh

namespace OMA.R_oeis_a140357_R3
open OMA.S_oeis_a140357

/-- First half. -/
def H1 : Prop :=
  ∀ (n x : ℕ), n % 2 = 0 → 1 ≤ n → 1 ≤ x → x ≤ n → ∃ j : ℕ, orbit n x j = orbit 1 1 (n - 1 + j)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n x : ℕ), n % 2 ≠ 0 → 1 ≤ n → 1 ≤ x → x ≤ n → ∃ j : ℕ, orbit n x j = orbit 1 1 (n - 1 + j)

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a140357.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n x
  by_cases hc : n % 2 = 0
  · exact @h1 n x hc
  · exact @h2 n x hc

end OMA.R_oeis_a140357_R3
