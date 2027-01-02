import OMAStatements.S_mo_234932_c2

-- Reduction mo-234932-c2.R1 of Specific type operators and basic sequences
-- Credit: @adavidzh

namespace OMA.R_mo_234932_c2_R1
open OMA.S_mo_234932_c2

/-- First half. -/
def H1 : Prop :=
  ∀ (T : SeqSpace → SeqSpace), Function.Injective T → LinearOnDual T →
    ContinuousOnRapid T → ContinuousOnDual T → IsoOnHilbert T →
    Basic (fun j => T (e j))

/-- Second half. -/
def H2 : Prop :=
  ∀ (T : SeqSpace → SeqSpace), ¬ Function.Injective T → LinearOnDual T →
    ContinuousOnRapid T → ContinuousOnDual T → IsoOnHilbert T →
    Basic (fun j => T (e j))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_234932_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro T
  by_cases hc : Function.Injective T
  · exact @h1 T hc
  · exact @h2 T hc

end OMA.R_mo_234932_c2_R1
