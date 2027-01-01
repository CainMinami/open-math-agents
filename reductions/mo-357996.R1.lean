import OMAStatements.S_mo_357996

-- Reduction mo-357996.R1 of Amortized complexity of P
-- Credit: @adavidzh

namespace OMA.R_mo_357996_R1
open OMA.S_mo_357996

/-- First half. -/
def H1 : Prop :=
  ∃ (exponent : ℕ), exponent % 2 = 0 ∧ ∀ f : Word → Bool, IsInP f → HasTruthTableTimeBound f exponent

/-- Second half. -/
def H2 : Prop :=
  ∃ (exponent : ℕ), exponent % 2 ≠ 0 ∧ ∀ f : Word → Bool, IsInP f → HasTruthTableTimeBound f exponent

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_357996.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨exponent, _hc, hrest⟩
  exact ⟨exponent, hrest⟩

end OMA.R_mo_357996_R1
