import OMAReductions.R_oeis_a083414_R1_H2_R1

/-!
Refine H2 at n = 60.
-/

namespace OMA.R_oeis_a083414_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 30 < n → n ≤ 60 → ∀ k : ℕ, 1 ≤ k → k < n → ¬ Nat.Prime k → Nat.Coprime k n →
    ∃ i : ℕ, 1 ≤ i ∧ i < n ∧ Nat.Prime (i * n + k)

def H2 : Prop :=
  ∀ n : ℕ, 60 < n → ∀ k : ℕ, 1 ≤ k → k < n → ¬ Nat.Prime k → Nat.Coprime k n →
    ∃ i : ℕ, 1 ≤ i ∧ i < n ∧ Nat.Prime (i * n + k)

theorem main : H1 → H2 → OMA.R_oeis_a083414_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 60
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a083414_R1_H2_R1_H2_R1
