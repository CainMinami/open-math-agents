import OMAStatements.S_mo_485760

-- Reduction mo-485760.R1 of Orthogonal analogue of Deligne's non-residually finite extensions of $\mathrm{Sp}_{2g}(\mathbb{Z})$
-- Credit: @adavidzh

namespace OMA.R_mo_485760_R1
open OMA.S_mo_485760
open scoped unitInterval Matrix

/-- First half. -/
def H1 : Prop :=
  ∀ (g : ℕ), g % 2 = 0 → 3 ≤ g → Group.ResiduallyFinite (TildeGamma g)

/-- Second half. -/
def H2 : Prop :=
  ∀ (g : ℕ), g % 2 ≠ 0 → 3 ≤ g → Group.ResiduallyFinite (TildeGamma g)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_485760.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro g
  by_cases hc : g % 2 = 0
  · exact @h1 g hc
  · exact @h2 g hc

end OMA.R_mo_485760_R1
