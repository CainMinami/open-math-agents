import OMAReductions.R_oeis_a024451_R1_H2_R1_H4_R1

/-!
Refine H2 at r = 600.
-/

namespace OMA.R_oeis_a024451_R1_H2_R1_H4_R1_H2_R1

open OMA.S_oeis_a024451 (a)

def H1 : Prop :=
  ∀ r : ℕ, 300 < r → r ≤ 600 → r.Prime → 1000000 < r →
    r ∣ a (Nat.count Nat.Prime r) → ¬ r ∣ a (Nat.count Nat.Prime r) / r

def H2 : Prop :=
  ∀ r : ℕ, 600 < r → r.Prime → 1000000 < r →
    r ∣ a (Nat.count Nat.Prime r) → ¬ r ∣ a (Nat.count Nat.Prime r) / r

theorem main : H1 → H2 → OMA.R_oeis_a024451_R1_H2_R1_H4_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 600
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a024451_R1_H2_R1_H4_R1_H2_R1
