import OMAStatements.S_mo_453096

-- Reduction mo-453096.R1 of What is the latest progress on the Andrews-Curtis Conjecture?
-- Credit: @adavidzh

namespace OMA.R_mo_453096_R1
open OMA.S_mo_453096

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (r : Relators n), n % 2 = 0 → Subgroup.normalClosure (Set.range r) = ⊤ →
      Relation.ReflTransGen Move r (FreeGroup.of : Relators n)

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (r : Relators n), n % 2 ≠ 0 → Subgroup.normalClosure (Set.range r) = ⊤ →
      Relation.ReflTransGen Move r (FreeGroup.of : Relators n)

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_453096.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n r
  by_cases hc : n % 2 = 0
  · exact @h1 n r hc
  · exact @h2 n r hc

end OMA.R_mo_453096_R1
