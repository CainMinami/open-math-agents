import OMAStatements.S_mo_144412

-- Reduction mo-144412.R1 of Does a finitely generated aspherical group have an aspherical presentation with a finite generating set?
-- Credit: @adavidzh

namespace OMA.R_mo_144412_R1
open OMA.S_mo_144412

/-- First half. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G], Nonempty G → Group.FG G → HasAsphericalPresentation G ℕ →
      ∃ n : ℕ, HasAsphericalPresentation G (Fin n)

/-- Second half. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G], ¬ Nonempty G → Group.FG G → HasAsphericalPresentation G ℕ →
      ∃ n : ℕ, HasAsphericalPresentation G (Fin n)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_144412.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro G _inst1
  by_cases hc : Nonempty G
  · exact @h1 G _inst1 hc
  · exact @h2 G _inst1 hc

end OMA.R_mo_144412_R1
