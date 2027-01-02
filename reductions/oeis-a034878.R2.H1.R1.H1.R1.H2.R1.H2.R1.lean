import OMAReductions.R_oeis_a034878_R2_H1_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 600.
-/

namespace OMA.R_oeis_a034878_R2_H1_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a034878

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 600 → 10 ^ 12 < k → Odd k → ¬k.Prime → ¬(k - 1).Prime →
    120 ∣ k * (k - 1) →
    (∀ p : ℕ, p.Prime → p ∣ k * (k - 1) → p.factorial ∣ k * (k - 1)) →
    (∀ p q : ℕ, p.Prime → q.Prime → p ∣ k * (k - 1) →
      q ^ (p / q) ∣ k ∨ q ^ (p / q) ∣ k - 1) →
    (∃ p : ℕ, p.Prime ∧ p ∣ k * (k - 1) ∧ 19 < p) →
    ¬IsJordanPolya (k * (k - 1))

def H2 : Prop :=
  ∀ k : ℕ, 600 < k → 10 ^ 12 < k → Odd k → ¬k.Prime → ¬(k - 1).Prime →
    120 ∣ k * (k - 1) →
    (∀ p : ℕ, p.Prime → p ∣ k * (k - 1) → p.factorial ∣ k * (k - 1)) →
    (∀ p q : ℕ, p.Prime → q.Prime → p ∣ k * (k - 1) →
      q ^ (p / q) ∣ k ∨ q ^ (p / q) ∣ k - 1) →
    (∃ p : ℕ, p.Prime ∧ p ∣ k * (k - 1) ∧ 19 < p) →
    ¬IsJordanPolya (k * (k - 1))

theorem main : H1 → H2 → OMA.R_oeis_a034878_R2_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 600
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a034878_R2_H1_R1_H1_R1_H2_R1_H2_R1
