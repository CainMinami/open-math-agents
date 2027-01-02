import OMAReductions.R_Green61_green_61_R1_H1_R1_H2_R1

/-!
Refine H2 at k = 20.
-/

namespace OMA.R_Green61_green_61_R1_H1_R1_H2_R1_H2_R1

open Filter Pointwise

def H1 : Prop :=
  ∀ k : ℕ, 10 < k → k ≤ 20 → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Finset ℕ), (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A → n ^ (k - 1) ≤ A.card ^ k

def H2 : Prop :=
  ∀ k : ℕ, 20 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (A : Finset ℕ), (Finset.Icc 1 n).image (· ^ 2) ⊆ A + A → n ^ (k - 1) ≤ A.card ^ k

theorem main : H1 → H2 → OMA.R_Green61_green_61_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 20
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_Green61_green_61_R1_H1_R1_H2_R1_H2_R1
