import OMAReductions.R_oeis_a137876_R1_H1_R1

/-!
Refine H2 at m = 614.
-/

namespace OMA.R_oeis_a137876_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 307 < m → m ≤ 614 → m % 3 = 0 →
    ∃ n p q : ℕ, 1 ≤ n ∧ p.Prime ∧ q.Prime ∧ p < 18 * n ∧ 18 * n < q ∧
      q - p = 2 * m ∧ ∀ r : ℕ, p < r → r < q → ¬ r.Prime

def H2 : Prop :=
  ∀ m : ℕ, 614 < m → m % 3 = 0 →
    ∃ n p q : ℕ, 1 ≤ n ∧ p.Prime ∧ q.Prime ∧ p < 18 * n ∧ 18 * n < q ∧
      q - p = 2 * m ∧ ∀ r : ℕ, p < r → r < q → ¬ r.Prime

theorem main : H1 → H2 → OMA.R_oeis_a137876_R1_H1_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 614
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a137876_R1_H1_R1_H2_R1
