import OMAStatements.S_oeis_a330026_c2

-- Reduction oeis-a330026-c2.R1 of A330026: a(n) is the number of integers k > prime(n) such that all rows (after the initial row) of the triangle of absolute differences of 
-- Credit: @adavidzh

namespace OMA.R_oeis_a330026_c2_R1
open OMA.S_oeis_a330026_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → 2 ≤ n → pr n + 2 ≤ pr (n + 1) ∧ pr (n + 1) ≤ pr n + 2 * a n

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → 2 ≤ n → pr n + 2 ≤ pr (n + 1) ∧ pr (n + 1) ≤ pr n + 2 * a n

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a330026_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_oeis_a330026_c2_R1
