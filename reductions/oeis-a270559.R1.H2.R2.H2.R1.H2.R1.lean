import OMAReductions.R_oeis_a270559_R1_H2_R2_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a270559_R1_H2_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1200 → ∃ x : ℤ, x ≠ 0 ∧ ∃ m : ℕ, 0 < m ∧ (n : ℤ) = x ^ 4 + x ^ 3 + (m : ℤ) ∧
      (∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even ((8 * m + 1).factorization p)) ∧
      ((8 * m + 1).Prime → ¬ IsSquare m)

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → ∃ x : ℤ, x ≠ 0 ∧ ∃ m : ℕ, 0 < m ∧ (n : ℤ) = x ^ 4 + x ^ 3 + (m : ℤ) ∧
      (∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even ((8 * m + 1).factorization p)) ∧
      ((8 * m + 1).Prime → ¬ IsSquare m)

theorem main : H1 → H2 → OMA.R_oeis_a270559_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a270559_R1_H2_R2_H2_R1_H2_R1
