import OMAReductions.R_oeis_a099120_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 600.
-/

namespace OMA.R_oeis_a099120_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a099120

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 600 → Odd k → ¬ k.Prime → ¬ (k + 1).Prime → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p * p ∣ k ∧ q * q ∣ k + 1 ∧ p * q ∣ kempner k ∧ kempner k < k) → kempner k ≠ kempner (k + 1)

def H2 : Prop :=
  ∀ k : ℕ, 600 < k → Odd k → ¬ k.Prime → ¬ (k + 1).Prime → (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p * p ∣ k ∧ q * q ∣ k + 1 ∧ p * q ∣ kempner k ∧ kempner k < k) → kempner k ≠ kempner (k + 1)

theorem main : H1 → H2 → OMA.R_oeis_a099120_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 600
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a099120_R1_H2_R1_H2_R1_H2_R1
