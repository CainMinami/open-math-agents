import OMAStatements.S_oeis_a392184

-- Reduction oeis-a392184.R1 of A392184: a(n) is the least k for which omega(k)*omega(k + 1)*omega(k + 2) = n where omega = A001221, or -1 if no such k exists.
-- Credit: @adavidzh

namespace OMA.R_oeis_a392184_R1
open OMA.S_oeis_a392184
open Classical in

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ), p % 2 = 0 → p.Prime → 2 < p → a p = (A075590 p : ℤ) - 1

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ), p % 2 ≠ 0 → p.Prime → 2 < p → a p = (A075590 p : ℤ) - 1

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a392184.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p
  by_cases hc : p % 2 = 0
  · exact @h1 p hc
  · exact @h2 p hc

end OMA.R_oeis_a392184_R1
