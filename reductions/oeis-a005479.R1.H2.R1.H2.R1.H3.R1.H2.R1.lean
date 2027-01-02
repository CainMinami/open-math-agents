import OMAReductions.R_oeis_a005479_R1_H2_R1_H2_R1_H3_R1

/-!
Refine H2 at a = 662.
-/

namespace OMA.R_oeis_a005479_R1_H2_R1_H2_R1_H3_R1_H2_R1

open OMA.S_oeis_a005479

def H1 : Prop :=
  ∀ a : ℕ, 331 < a → a ≤ 662 → a % 2 = 1 → ¬ (lucas (2 ^ a)).Prime

def H2 : Prop :=
  ∀ a : ℕ, 662 < a → a % 2 = 1 → ¬ (lucas (2 ^ a)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a005479_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 a hlo
  by_cases h : a ≤ 662
  · exact h1 a hlo h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a005479_R1_H2_R1_H2_R1_H3_R1_H2_R1
