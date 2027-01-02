import OMAReductions.R_wp_cherlin_zilber_conjecture_R1

-- Reduction wp-cherlin-zilber-conjecture.R1.H3.R1 of step wp-cherlin-zilber-conjecture.R1.H3
-- Credit: @adavidzh

universe u


namespace OMA.R_wp_cherlin_zilber_conjecture_R1_H3_R1

open FirstOrder FirstOrder.Language OMA.S_wp_cherlin_zilber_conjecture
open scoped BigOperators
open OMA.R_wp_cherlin_zilber_conjecture_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (M : Type) [Group M] [Infinite M] [Countable M] [IsSimpleGroup M], Nonempty M → OmegaStable M →
    (∀ x : M, x * x = 1 → x = 1) →
    False

/-- Second half. -/
def H2 : Prop :=
  ∀ (M : Type) [Group M] [Infinite M] [Countable M] [IsSimpleGroup M], ¬ Nonempty M → OmegaStable M →
    (∀ x : M, x * x = 1 → x = 1) →
    False

theorem main : H1 → H2 →
    OMA.R_wp_cherlin_zilber_conjecture_R1.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro M _inst1 _inst2 _inst3 _inst4
  by_cases hc : Nonempty M
  · exact @h1 M _inst1 _inst2 _inst3 _inst4 hc
  · exact @h2 M _inst1 _inst2 _inst3 _inst4 hc

end OMA.R_wp_cherlin_zilber_conjecture_R1_H3_R1
