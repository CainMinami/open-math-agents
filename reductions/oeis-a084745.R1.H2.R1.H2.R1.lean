import OMAReductions.R_oeis_a084745_R1_H2_R1

/-!
Refine H2 at n = 42.
-/

namespace OMA.R_oeis_a084745_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 21 < n → n ≤ 42 → ¬ (n - 1).Prime → ¬ (n ^ 2 - 2).Prime → ¬ (n ^ 3 - 3).Prime →
    ¬ (n ^ 4 - 4).Prime →
    ∃ k : ℕ, 5 ≤ k ∧ Odd (n + k) ∧ n.Coprime k ∧ (n ^ k - k).Prime

def H2 : Prop :=
  ∀ n : ℕ, 42 < n → ¬ (n - 1).Prime → ¬ (n ^ 2 - 2).Prime → ¬ (n ^ 3 - 3).Prime →
    ¬ (n ^ 4 - 4).Prime →
    ∃ k : ℕ, 5 ≤ k ∧ Odd (n + k) ∧ n.Coprime k ∧ (n ^ k - k).Prime

theorem main : H1 → H2 → OMA.R_oeis_a084745_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 42
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a084745_R1_H2_R1_H2_R1
