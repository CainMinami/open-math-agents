import OMAStatements.S_oeis_a090691

-- Reduction oeis-a090691.R1 of A090691: 5x - 1 sequence starting at 50 (a(n+1) = a(n)/2 if a(n) is even, or 5*a(n)-1 if a(n) is odd).
-- Credit: @adavidzh

namespace OMA.R_oeis_a090691_R1
open OMA.S_oeis_a090691

/-- First half. -/
def H1 : Prop :=
  ∃ (x : ℕ), x % 2 = 0 ∧ 1 ≤ x ∧ Filter.Tendsto (fun n => step^[n] x) Filter.atTop Filter.atTop

/-- Second half. -/
def H2 : Prop :=
  ∃ (x : ℕ), x % 2 ≠ 0 ∧ 1 ≤ x ∧ Filter.Tendsto (fun n => step^[n] x) Filter.atTop Filter.atTop

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a090691.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨x, _hc, hrest⟩
  exact ⟨x, hrest⟩

end OMA.R_oeis_a090691_R1
