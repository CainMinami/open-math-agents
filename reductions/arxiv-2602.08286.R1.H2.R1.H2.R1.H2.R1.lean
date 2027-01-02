import OMAReductions.R_arxiv_2602_08286_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 10392.
-/

namespace OMA.R_arxiv_2602_08286_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 5196 < n → n ≤ 10392 → ¬ ((2 * n - 1).Prime ∧ (n ^ 2 - n + 1).Prime) →
    ¬ ((n ^ 2 - n + 1).Prime ∧ (1 + n * (n - 1) ^ 2).Prime) →
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ n = x + y ∧ Nat.Coprime x y ∧
      Nat.Prime (x + n * y) ∧ Nat.Prime (x ^ 2 + n * y ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 10392 < n → ¬ ((2 * n - 1).Prime ∧ (n ^ 2 - n + 1).Prime) →
    ¬ ((n ^ 2 - n + 1).Prime ∧ (1 + n * (n - 1) ^ 2).Prime) →
    ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ n = x + y ∧ Nat.Coprime x y ∧
      Nat.Prime (x + n * y) ∧ Nat.Prime (x ^ 2 + n * y ^ 2)

theorem main : H1 → H2 → OMA.R_arxiv_2602_08286_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 10392
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2602_08286_R1_H2_R1_H2_R1_H2_R1
