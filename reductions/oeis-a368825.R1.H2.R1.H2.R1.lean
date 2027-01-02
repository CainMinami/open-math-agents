import OMAReductions.R_oeis_a368825_R1_H2_R1

/-!
Refine H2 at m = 1200.
-/

namespace OMA.R_oeis_a368825_R1_H2_R1_H2_R1

open OMA.S_oeis_a368825

def H1 : Prop :=
  ∀ m : ℕ, 600 < m → m ≤ 1200 → Squarefree m →
    ∃ n b : ℕ, 1 ≤ n ∧ a n + (n + 1) = m * b ∧
      m.Coprime b ∧ (∀ p : ℕ, b.factorization p ≠ 1)

def H2 : Prop :=
  ∀ m : ℕ, 1200 < m → Squarefree m →
    ∃ n b : ℕ, 1 ≤ n ∧ a n + (n + 1) = m * b ∧
      m.Coprime b ∧ (∀ p : ℕ, b.factorization p ≠ 1)

theorem main : H1 → H2 → OMA.R_oeis_a368825_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1200
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a368825_R1_H2_R1_H2_R1
