import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at d = 600.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ d : ℕ, 300 < d → d ≤ 600 → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∀ S : Finset ℕ,
      (∀ n ∈ S, n < X ∧ Odd n ∧ ¬ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1) →
      d * S.card < X

def H2 : Prop :=
  ∀ d : ℕ, 600 < d → ∃ N : ℕ, ∀ X : ℕ, N ≤ X →
    ∀ S : Finset ℕ,
      (∀ n ∈ S, n < X ∧ Odd n ∧ ¬ ∃ t : ℕ, CollatzConjecture.collatzStep^[t] n = 1) →
      d * S.card < X

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 d hlo
  by_cases h : d ≤ 600
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h)

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1
