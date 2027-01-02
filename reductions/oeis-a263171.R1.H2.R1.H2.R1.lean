import OMAReductions.R_oeis_a263171_R1_H2_R1

/-!
Refine H2 at n = 70.
-/

namespace OMA.R_oeis_a263171_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 35 < n → n ≤ 70 → ∃ p m : ℕ, 5 ≤ p ∧ 1 ≤ m ∧
    p.Prime ∧ (p + 2 * m).Prime ∧ (p + 2 * m + 2 * n).Prime ∧ (p + 4 * m + 2 * n).Prime ∧
    (∀ k : ℕ, p < k → k < p + 2 * m → ¬ k.Prime) ∧
    (∀ k : ℕ, p + 2 * m < k → k < p + 2 * m + 2 * n → ¬ k.Prime) ∧
    (∀ k : ℕ, p + 2 * m + 2 * n < k → k < p + 4 * m + 2 * n → ¬ k.Prime)

def H2 : Prop :=
  ∀ n : ℕ, 70 < n → ∃ p m : ℕ, 5 ≤ p ∧ 1 ≤ m ∧
    p.Prime ∧ (p + 2 * m).Prime ∧ (p + 2 * m + 2 * n).Prime ∧ (p + 4 * m + 2 * n).Prime ∧
    (∀ k : ℕ, p < k → k < p + 2 * m → ¬ k.Prime) ∧
    (∀ k : ℕ, p + 2 * m < k → k < p + 2 * m + 2 * n → ¬ k.Prime) ∧
    (∀ k : ℕ, p + 2 * m + 2 * n < k → k < p + 4 * m + 2 * n → ¬ k.Prime)

theorem main : H1 → H2 → OMA.R_oeis_a263171_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 70
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a263171_R1_H2_R1_H2_R1
