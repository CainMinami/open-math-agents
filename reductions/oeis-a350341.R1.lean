import OMAStatements.S_oeis_a350341

-- Reduction oeis-a350341.R1 of A350341: a(n) is the smallest abelian order with precisely 2^n groups.
-- Credit: @adavidzh

namespace OMA.R_oeis_a350341_R1
open OMA.S_oeis_a350341

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (m m' : ℕ), n % 2 = 0 → isLeast n m → isLeast (n + 1) m' → Nat.minFac m' ≥ Nat.minFac m

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (m m' : ℕ), n % 2 ≠ 0 → isLeast n m → isLeast (n + 1) m' → Nat.minFac m' ≥ Nat.minFac m

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a350341.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n m m'
  by_cases hc : n % 2 = 0
  · exact @h1 n m m' hc
  · exact @h2 n m m' hc

end OMA.R_oeis_a350341_R1
