import OMAStatements.S_oeis_a285173

-- Reduction oeis-a285173.R1 of A285173: Numbers n such that A002496(n+1) < A002496(n)^(1+1/n).
-- Credit: @adavidzh

namespace OMA.R_oeis_a285173_R1
open OMA.S_oeis_a285173

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 1 ≤ n → (Cond n ↔ n ∉ ({1, 2, 4, 351} : Finset ℕ))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 1 ≤ n → (Cond n ↔ n ∉ ({1, 2, 4, 351} : Finset ℕ))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a285173.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a285173_R1
