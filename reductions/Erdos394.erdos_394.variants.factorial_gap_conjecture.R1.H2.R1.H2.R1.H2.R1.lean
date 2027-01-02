import OMAReductions.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R1_H2_R1_H2_R1

/-!
Refine H2 at N = 600.
-/

namespace OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R1_H2_R1_H2_R1_H2_R1

open scoped Nat

def H1 : Prop :=
  ∀ N : ℕ, 300 < N → N ≤ 600 → ∃ n ≥ N, ∀ j a q : ℕ, 1 ≤ j → j + 2 < n → a + 3 ≤ n ! →
    (j + 1)! * (a + 3 + j).choose (j + 1) = n ! * q →
    ¬ (a + 3 + j ∣ (a + 1) * (a + 2) * q) →
    ∃ b < a, n ! ∣ (j + 2)! * (b + (j + 2)).choose (j + 2)

def H2 : Prop :=
  ∀ N : ℕ, 600 < N → ∃ n ≥ N, ∀ j a q : ℕ, 1 ≤ j → j + 2 < n → a + 3 ≤ n ! →
    (j + 1)! * (a + 3 + j).choose (j + 1) = n ! * q →
    ¬ (a + 3 + j ∣ (a + 1) * (a + 2) * q) →
    ∃ b < a, n ! ∣ (j + 2)! * (b + (j + 2)).choose (j + 2)

theorem main : H1 → H2 → OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 N hlo
  by_cases h : N ≤ 600
  · exact h1 N hlo h
  · exact h2 N (Nat.lt_of_not_ge h)

end OMA.R_Erdos394_erdos_394_variants_factorial_gap_conjecture_R1_H2_R1_H2_R1_H2_R1
