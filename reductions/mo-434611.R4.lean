import OMAStatements.S_mo_434611

-- Reduction mo-434611.R4 of Does "achieving more GH-distances than some compact space" imply compactness?
-- Credit: @adavidzh

namespace OMA.R_mo_434611_R4
open OMA.S_mo_434611

/-- First half. -/
def H1 : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y], Nonempty X → CompactSpace X →
      (∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z],
        AchievesDistance X Z → AchievesDistance Y Z) → CompactSpace Y

/-- Second half. -/
def H2 : Prop :=
  ∀ (X Y : Type) [MetricSpace X] [MetricSpace Y] [CompleteSpace X] [CompleteSpace Y], ¬ Nonempty X → CompactSpace X →
      (∀ (Z : Type) [MetricSpace Z] [CompleteSpace Z],
        AchievesDistance X Z → AchievesDistance Y Z) → CompactSpace Y

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_434611.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro X Y _inst1 _inst2 _inst3 _inst4
  by_cases hc : Nonempty X
  · exact @h1 X Y _inst1 _inst2 _inst3 _inst4 hc
  · exact @h2 X Y _inst1 _inst2 _inst3 _inst4 hc

end OMA.R_mo_434611_R4
