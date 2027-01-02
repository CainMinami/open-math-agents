import OMAStatements.S_mo_268929

-- Reduction mo-268929.R3 of Is there a composite number for which this game with composite numbers never ends?
-- Credit: @adavidzh

namespace OMA.R_mo_268929_R3
open OMA.S_mo_268929

/-- First half. -/
def H1 : Prop :=
  ∃ (n : ℕ), n % 2 = 0 ∧ 1 < n ∧ ¬ n.Prime ∧ ∀ i : ℕ, 2 ≤ omega (step^[i] n)

/-- Second half. -/
def H2 : Prop :=
  ∃ (n : ℕ), n % 2 ≠ 0 ∧ 1 < n ∧ ¬ n.Prime ∧ ∀ i : ℕ, 2 ≤ omega (step^[i] n)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_268929.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨n, _hc, hrest⟩
  exact ⟨n, hrest⟩

end OMA.R_mo_268929_R3
