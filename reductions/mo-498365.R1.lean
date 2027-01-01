import OMAStatements.S_mo_498365

-- Reduction mo-498365.R1 of Suppose that $S^6$ admits a complex structure, is there an almost complex submanifold of $S^6$?
-- Credit: @adavidzh

namespace OMA.R_mo_498365_R1
open OMA.S_mo_498365
open scoped ContDiff

/-- First half. -/
def H1 : Prop :=
  ∀ (ι : Type) (U : ι → Set C3) (ψ : ι → C3 → E7), Nonempty ι → IsComplexAtlas ι U ψ →
      ∃ (N : Set E7) (d : ℕ), (d = 2 ∨ d = 4) ∧ IsAlmostComplexSubmanifold U ψ N d

/-- Second half. -/
def H2 : Prop :=
  ∀ (ι : Type) (U : ι → Set C3) (ψ : ι → C3 → E7), ¬ Nonempty ι → IsComplexAtlas ι U ψ →
      ∃ (N : Set E7) (d : ℕ), (d = 2 ∨ d = 4) ∧ IsAlmostComplexSubmanifold U ψ N d

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_498365.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ι U ψ
  by_cases hc : Nonempty ι
  · exact @h1 ι U ψ hc
  · exact @h2 ι U ψ hc

end OMA.R_mo_498365_R1
