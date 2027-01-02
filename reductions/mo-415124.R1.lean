import OMAStatements.S_mo_415124

-- Reduction mo-415124.R1 of Question about infinitude of $m$-irregular primes
-- Credit: @adavidzh

namespace OMA.R_mo_415124_R1
open OMA.S_mo_415124

/-- First half. -/
def H1 : Prop :=
  ∃ (m : ℕ), m % 2 = 0 ∧ 0 < m ∧ Squarefree m ∧ m % 4 ≠ 3 ∧
    (twistPrimes m).Finite ∧ (familyPrimes m).Infinite

/-- Second half. -/
def H2 : Prop :=
  ∃ (m : ℕ), m % 2 ≠ 0 ∧ 0 < m ∧ Squarefree m ∧ m % 4 ≠ 3 ∧
    (twistPrimes m).Finite ∧ (familyPrimes m).Infinite

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_415124.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨m, _hc, hrest⟩
  exact ⟨m, hrest⟩

end OMA.R_mo_415124_R1
