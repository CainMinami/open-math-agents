import OMAReductions.R_OeisA228425_conjecture_2_R2_H1_R1

/-!
Refine H2 at k = 4000.
-/

namespace OMA.R_OeisA228425_conjecture_2_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 2000 < k → k ≤ 4000 → k % 6 = 3 → (k + 2).Prime → (7 * k - 2).Prime →
    ((2 * k + 1).Prime ∨ (3 * k - 2).Prime) →
    ((6 * k - 1).Prime ∨ (6 * k - 7).Prime) →
    ∃ n : ℕ, 1 < n ∧ ∀ x y : ℕ, 0 < x → 0 < y → x + y = n →
      ¬ Nat.Prime (Nat.polygonalNumber k x + Nat.polygonalNumber (k + 1) y)

def H2 : Prop :=
  ∀ k : ℕ, 4000 < k → k % 6 = 3 → (k + 2).Prime → (7 * k - 2).Prime →
    ((2 * k + 1).Prime ∨ (3 * k - 2).Prime) →
    ((6 * k - 1).Prime ∨ (6 * k - 7).Prime) →
    ∃ n : ℕ, 1 < n ∧ ∀ x y : ℕ, 0 < x → 0 < y → x + y = n →
      ¬ Nat.Prime (Nat.polygonalNumber k x + Nat.polygonalNumber (k + 1) y)

theorem main : H1 → H2 → OMA.R_OeisA228425_conjecture_2_R2_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 4000
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_OeisA228425_conjecture_2_R2_H1_R1_H2_R1
