import OMAReductions.R_mo_386233_R1_H1_R1

/-!
Refine H2 at k = 600.
-/

namespace OMA.R_mo_386233_R1_H1_R1_H2_R1

open scoped Nat

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 600 → ∃ (N : ℕ) (a b : Fin k → ℕ),
    (∀ i, a i * b i = N ∧
      (∀ x ∈ ({a i, b i} : Finset ℕ), x.Prime ∨ (∃ n : ℕ, 5 ≤ n ∧ x = n ! / 2) ∨
        ∃ p m : ℕ, p.Prime ∧ 4 ≤ p ^ m ∧ x = p ^ m * ((p ^ m) ^ 2 - 1) / Nat.gcd 2 (p ^ m - 1))) ∧
    ∀ i j, i ≠ j → a i ≠ a j ∧ a i ≠ b j

def H2 : Prop :=
  ∀ k : ℕ, 600 < k → ∃ (N : ℕ) (a b : Fin k → ℕ),
    (∀ i, a i * b i = N ∧
      (∀ x ∈ ({a i, b i} : Finset ℕ), x.Prime ∨ (∃ n : ℕ, 5 ≤ n ∧ x = n ! / 2) ∨
        ∃ p m : ℕ, p.Prime ∧ 4 ≤ p ^ m ∧ x = p ^ m * ((p ^ m) ^ 2 - 1) / Nat.gcd 2 (p ^ m - 1))) ∧
    ∀ i j, i ≠ j → a i ≠ a j ∧ a i ≠ b j

theorem main : H1 → H2 → OMA.R_mo_386233_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 600
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_mo_386233_R1_H1_R1_H2_R1
