import OMAReductions.R_Erdos396_erdos_396_R25_H2_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_Erdos396_erdos_396_R25_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 300 → ∃ n : ℕ, m ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ 2 * m → p ^ m ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → 2 * m < p → p ≤ n → n % p < m →
      p ^ 2 ≤ 2 * (n % (p ^ 2)))

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → ∃ n : ℕ, m ≤ n ∧
    (∀ p : ℕ, p.Prime → p ≤ 2 * m → p ^ m ∣ n + 1) ∧
    (∀ p : ℕ, p.Prime → 2 * m < p → p ≤ n → n % p < m →
      p ^ 2 ≤ 2 * (n % (p ^ 2)))

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R25_H2_R1.H2 := by
  intro h1 h2 m hn
  by_cases h : m ≤ 300
  · exact h1 m hn h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_Erdos396_erdos_396_R25_H2_R1_H2_R1
