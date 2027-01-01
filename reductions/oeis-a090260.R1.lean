import OMAStatements.S_oeis_a090260

-- Reduction oeis-a090260.R1 of A090260: Beginning with 1, distinct numbers such that concatenation a(n+1), a(n), a(n+1) is a prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a090260_R1
open OMA.S_oeis_a090260

/-- First half. -/
def H1 : Prop :=
  ∀ (m : ℕ), m % 2 = 0 → 0 < m → Nat.Coprime m 10 → ∃ n : ℕ, a n = m

/-- Second half. -/
def H2 : Prop :=
  ∀ (m : ℕ), m % 2 ≠ 0 → 0 < m → Nat.Coprime m 10 → ∃ n : ℕ, a n = m

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a090260.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro m
  by_cases hc : m % 2 = 0
  · exact @h1 m hc
  · exact @h2 m hc

end OMA.R_oeis_a090260_R1
