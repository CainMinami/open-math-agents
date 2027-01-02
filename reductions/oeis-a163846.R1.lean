import OMAStatements.S_oeis_a163846

-- Reduction oeis-a163846.R1 of A163846: Starting from a(1)=5, a(n+1) is the smallest prime > a(n) such that 2*a(n)-a(n+1) is also prime.
-- Credit: @adavidzh

namespace OMA.R_oeis_a163846_R1
open OMA.S_oeis_a163846

/-- First half. -/
def H1 : Prop :=
  ∀ (p q : ℕ), p % 2 = 0 → p.Prime → q.Prime → 3 < p → 3 < q →
      (Relation.ReflTransGen Adj p q ↔ (C p ↔ C q))

/-- Second half. -/
def H2 : Prop :=
  ∀ (p q : ℕ), p % 2 ≠ 0 → p.Prime → q.Prime → 3 < p → 3 < q →
      (Relation.ReflTransGen Adj p q ↔ (C p ↔ C q))

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a163846.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p q
  by_cases hc : p % 2 = 0
  · exact @h1 p q hc
  · exact @h2 p q hc

end OMA.R_oeis_a163846_R1
