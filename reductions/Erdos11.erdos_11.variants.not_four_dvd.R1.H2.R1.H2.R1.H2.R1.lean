import OMAReductions.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1_H2_R1

/-!
Split H2 at m = 800.
-/

namespace OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 500 < m → m ≤ 800 → m % 2 = 1 → ¬ 3 ∣ m →
    ¬ Squarefree (2 * m - 1) →
    ∃ j : ℕ, 0 < j ∧ 2 ^ j < m ∧ m % 9 ≠ (2 : ℕ) ^ (j % 6) % 9 ∧
      ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ p * p ∣ m - 2 ^ j

def H2 : Prop :=
  ∀ m : ℕ, 800 < m → m % 2 = 1 → ¬ 3 ∣ m →
    ¬ Squarefree (2 * m - 1) →
    ∃ j : ℕ, 0 < j ∧ 2 ^ j < m ∧ m % 9 ≠ (2 : ℕ) ^ (j % 6) % 9 ∧
      ∀ p : ℕ, p.Prime → 5 ≤ p → ¬ p * p ∣ m - 2 ^ j

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hn
  by_cases h : m ≤ 800
  · exact h1 m hn h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_Erdos11_erdos_11_variants_not_four_dvd_R1_H2_R1_H2_R1_H2_R1
