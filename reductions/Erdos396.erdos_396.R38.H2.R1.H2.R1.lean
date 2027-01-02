import OMAReductions.R_Erdos396_erdos_396_R38_H2_R1

/-!
Refine H2 at m = 10.
-/

namespace OMA.R_Erdos396_erdos_396_R38_H2_R1_H2_R1

open Nat Finset

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 10 → ∃ n : ℕ, m ≤ n ∧ m.factorial ^ (m + 1) ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → m < p → p ∣ n.choose m →
      ¬ p ^ 2 ∣ n.choose m ∧ ∃ j : ℕ, 0 < j ∧ p ^ j ≤ 2 * (n % p ^ j)

def H2 : Prop :=
  ∀ m : ℕ, 10 < m → ∃ n : ℕ, m ≤ n ∧ m.factorial ^ (m + 1) ∣ n + 1 ∧
    ∀ p : ℕ, p.Prime → m < p → p ∣ n.choose m →
      ¬ p ^ 2 ∣ n.choose m ∧ ∃ j : ℕ, 0 < j ∧ p ^ j ≤ 2 * (n % p ^ j)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R38_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 10
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R38_H2_R1_H2_R1
