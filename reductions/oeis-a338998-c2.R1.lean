import OMAStatements.S_oeis_a338998_c2

-- Reduction oeis-a338998-c2.R1 of A338998: Composite numbers k such that phi(k) divides p*(k - 1) for some prime factor p of k - 1.
-- Credit: @adavidzh

namespace OMA.R_oeis_a338998_c2_R1
open OMA.S_oeis_a338998_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n y : ℕ), n % 2 = 0 → 2 ≤ n → 1 < y → y * Nat.totient n ≠ n - 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (n y : ℕ), n % 2 ≠ 0 → 2 ≤ n → 1 < y → y * Nat.totient n ≠ n - 1

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a338998_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n y
  by_cases hc : n % 2 = 0
  · exact @h1 n y hc
  · exact @h2 n y hc

end OMA.R_oeis_a338998_c2_R1
