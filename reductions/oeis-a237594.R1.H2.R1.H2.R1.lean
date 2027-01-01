import OMAReductions.R_oeis_a237594_R1_H2_R1

/-!
Refine H2 at p = 4000.
-/

namespace OMA.R_oeis_a237594_R1_H2_R1_H2_R1

open OMA.S_oeis_a237594

def H1 : Prop :=
  ∀ p : ℕ, 2000 < p → p ≤ 4000 → Nat.Prime p →
    ¬ IsPrimitiveRootMod 2 p →
    ¬ IsPrimitiveRootMod 5 p →
    ¬ IsPrimitiveRootMod 52 p →
    ¬ IsPrimitiveRootMod 877 p →
    ∃ q : ℕ, Nat.Prime q ∧ 2 * q < p ∧ IsPrimitiveRootMod (Nat.bell q) p

def H2 : Prop :=
  ∀ p : ℕ, 4000 < p → Nat.Prime p →
    ¬ IsPrimitiveRootMod 2 p →
    ¬ IsPrimitiveRootMod 5 p →
    ¬ IsPrimitiveRootMod 52 p →
    ¬ IsPrimitiveRootMod 877 p →
    ∃ q : ℕ, Nat.Prime q ∧ 2 * q < p ∧ IsPrimitiveRootMod (Nat.bell q) p

theorem main : H1 → H2 → OMA.R_oeis_a237594_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 4000
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a237594_R1_H2_R1_H2_R1
