import OMAStatements.S_mo_385374_c2

-- Reduction mo-385374-c2.R1 of Two majs for standard Young tableaux?
-- Credit: @adavidzh

namespace OMA.R_mo_385374_c2_R1
open OMA.S_mo_385374_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (s : List Cell), Nonempty (List Cell) → Shape s →
    Set.BijOn (phi s) (SYT s) (SYT s) ∧
    ∀ t ∈ SYT s, comaj natural (phi s t) + bStat s = comaj schur t

/-- Second half. -/
def H2 : Prop :=
  ∀ (s : List Cell), ¬ Nonempty (List Cell) → Shape s →
    Set.BijOn (phi s) (SYT s) (SYT s) ∧
    ∀ t ∈ SYT s, comaj natural (phi s t) + bStat s = comaj schur t

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_385374_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro s
  by_cases hc : Nonempty (List Cell)
  · exact @h1 s hc
  · exact @h2 s hc

end OMA.R_mo_385374_c2_R1
