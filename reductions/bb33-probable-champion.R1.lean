import OMAStatements.S_bb33_probable_champion

-- Reduction bb33-probable-champion.R1 of Prove that the probable BB(3,3) champion halts
-- Credit: @adavidzh

namespace OMA.R_bb33_probable_champion_R1
open OMA.S_bb33_probable_champion

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ), n % 2 = 0 → run n ≠ none

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ), n % 2 ≠ 0 → run n ≠ none

theorem main : H1 → H2 →
    type_of% @OMA.S_bb33_probable_champion.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n
  by_cases hc : n % 2 = 0
  · exact @h1 n hc
  · exact @h2 n hc

end OMA.R_bb33_probable_champion_R1
