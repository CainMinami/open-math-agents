import OMAReductions.R_oeis_a141822_R2_H2_R1

/-!
Refine H2 at n = 604.
-/

namespace OMA.R_oeis_a141822_R2_H2_R1_H2_R1

open OMA.S_oeis_a141822

def H1 : Prop :=
  ∀ n : ℕ, 302 < n → n ≤ 604 → (¬ ∃ a b : ℕ, n = 2 ^ a * 3 ^ b) → (¬ ∃ c : ℕ, n = 5 ^ c) →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Coprime k n ∧ cfMax k n ≤ 5

def H2 : Prop :=
  ∀ n : ℕ, 604 < n → (¬ ∃ a b : ℕ, n = 2 ^ a * 3 ^ b) → (¬ ∃ c : ℕ, n = 5 ^ c) →
    ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Coprime k n ∧ cfMax k n ≤ 5

theorem main : H1 → H2 → OMA.R_oeis_a141822_R2_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 604
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a141822_R2_H2_R1_H2_R1
