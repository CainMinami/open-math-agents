import OMAReductions.R_Erdos686_erdos_686_variants_square_R3_H2_R1

/-!
Refine H2 at r = 606.
-/

namespace OMA.R_Erdos686_erdos_686_variants_square_R3_H2_R1_H2_R1

def H1 : Prop :=
  ∀ r : ℕ, 303 < r → r ≤ 606 → r % 2 = 1 →
    ∃ k : ℕ, 2 ≤ k ∧ ∃ n m : ℕ, n + k ≤ m ∧
      ((r^2 : ℕ) : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m + i)) /
        (∏ i ∈ Finset.Icc 1 k, (n + i))

def H2 : Prop :=
  ∀ r : ℕ, 606 < r → r % 2 = 1 →
    ∃ k : ℕ, 2 ≤ k ∧ ∃ n m : ℕ, n + k ≤ m ∧
      ((r^2 : ℕ) : ℚ) = (∏ i ∈ Finset.Icc 1 k, (m + i)) /
        (∏ i ∈ Finset.Icc 1 k, (n + i))

theorem main : H1 → H2 → OMA.R_Erdos686_erdos_686_variants_square_R3_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 606
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_Erdos686_erdos_686_variants_square_R3_H2_R1_H2_R1
