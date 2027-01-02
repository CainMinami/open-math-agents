import OMAStatements.S_mo_503553

-- Reduction mo-503553.R1 of Stolz conjecture
-- Credit: @adavidzh

namespace OMA.R_mo_503553_R1
open OMA.S_mo_503553
open scoped ContDiff InnerProductSpace Topology

/-- First half. -/
def H1 : Prop :=
  ∀ (k : ℕ), k % 2 = 0 → 0 < k → ∀ (m : ℕ) (M : Set (E m)) (P : E m → EndE m),
      IsCompact M → TangentProjection (4 * k) M P → StringTangent (4 * k) M P →
      PositiveRicci M P → VanishingWittenGenus k M P

/-- Second half. -/
def H2 : Prop :=
  ∀ (k : ℕ), k % 2 ≠ 0 → 0 < k → ∀ (m : ℕ) (M : Set (E m)) (P : E m → EndE m),
      IsCompact M → TangentProjection (4 * k) M P → StringTangent (4 * k) M P →
      PositiveRicci M P → VanishingWittenGenus k M P

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_503553.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro k
  by_cases hc : k % 2 = 0
  · exact @h1 k hc
  · exact @h2 k hc

end OMA.R_mo_503553_R1
