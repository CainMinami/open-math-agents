import OMAReductions.R_oeis_a005117_R1_H2_R1_H3_R1

/-!
Refine H2 at n = 662.
-/

namespace OMA.R_oeis_a005117_R1_H2_R1_H3_R1_H2_R1

open OMA.S_oeis_a005117

def H1 : Prop :=
  ∀ n : ℕ, 331 < n → n ≤ 662 → 2 ∣ (∑ i ∈ Finset.range n, coeff i) →
    ∃ b ∈ primeBases n, 2 ∣ b ∧ b ≤ (n + 3) * (n + 4)

def H2 : Prop :=
  ∀ n : ℕ, 662 < n → 2 ∣ (∑ i ∈ Finset.range n, coeff i) →
    ∃ b ∈ primeBases n, 2 ∣ b ∧ b ≤ (n + 3) * (n + 4)

theorem main : H1 → H2 → OMA.R_oeis_a005117_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 662
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a005117_R1_H2_R1_H3_R1_H2_R1
