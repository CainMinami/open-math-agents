import OMAReductions.R_oeis_a005479_R1_H2_R1_H2_R1_H2_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_oeis_a005479_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a005479

def H1 : Prop :=
  ∀ a : ℕ, a ≤ 300 → (a = 20 ∨ a = 21 ∨ a = 24 ∨ a = 25 ∨ a = 26 ∨ a = 27 ∨ a = 29) →
    ¬ (lucas (2 ^ a)).Prime

def H2 : Prop :=
  ∀ a : ℕ, 300 < a → (a = 20 ∨ a = 21 ∨ a = 24 ∨ a = 25 ∨ a = 26 ∨ a = 27 ∨ a = 29) →
    ¬ (lucas (2 ^ a)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a005479_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 a
  by_cases h : a ≤ 300
  · exact h1 a h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_oeis_a005479_R1_H2_R1_H2_R1_H2_R1_H2_R1
