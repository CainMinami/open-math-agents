import OMAReductions.R_oeis_a230261_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 606.
-/

namespace OMA.R_oeis_a230261_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 303 < n → n ≤ 606 → 80 < n →
    ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 4 + 1).Prime ∧ p + q = 2 * n - 1

def H2 : Prop :=
  ∀ n : ℕ, 606 < n → 80 < n →
    ∃ p q : ℕ, 0 < q ∧ p.Prime ∧ (p + 6).Prime ∧ (q ^ 4 + 1).Prime ∧ p + q = 2 * n - 1

theorem main : H1 → H2 → OMA.R_oeis_a230261_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 606
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a230261_R1_H2_R1_H2_R1_H2_R1
