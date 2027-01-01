import OMAStatements.S_mo_218145

-- Reduction mo-218145.R1 of Do one-relator groups satisfy Haagerup property?
-- Credit: @adavidzh

namespace OMA.R_mo_218145_R1
open OMA.S_mo_218145

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (r : FreeGroup (Fin n)), n % 2 = 0 → HasHaagerupProperty (FreeGroup (Fin n) ⧸ Subgroup.normalClosure ({r} : Set (FreeGroup (Fin n))))

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (r : FreeGroup (Fin n)), n % 2 ≠ 0 → HasHaagerupProperty (FreeGroup (Fin n) ⧸ Subgroup.normalClosure ({r} : Set (FreeGroup (Fin n))))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_218145.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n r
  by_cases hc : n % 2 = 0
  · exact @h1 n r hc
  · exact @h2 n r hc

end OMA.R_mo_218145_R1
