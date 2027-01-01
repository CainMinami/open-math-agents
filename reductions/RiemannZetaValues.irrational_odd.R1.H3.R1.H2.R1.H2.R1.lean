import OMAReductions.R_RiemannZetaValues_irrational_odd_R1_H3_R1_H2_R1

/-!
Refine H2 at n = 606.
-/

namespace OMA.R_RiemannZetaValues_irrational_odd_R1_H3_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 303 < n → n ≤ 606 → ∀ ε : ℝ, 0 < ε →
    ∃ p q : ℤ,
      0 < |(q : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * n + 1)) - (p : ℝ)| ∧
      |(q : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * n + 1)) - (p : ℝ)| < ε

def H2 : Prop :=
  ∀ n : ℕ, 606 < n → ∀ ε : ℝ, 0 < ε →
    ∃ p q : ℤ,
      0 < |(q : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * n + 1)) - (p : ℝ)| ∧
      |(q : ℝ) * (∑' k : ℕ, (1 : ℝ) / ((k : ℝ) + 1) ^ (2 * n + 1)) - (p : ℝ)| < ε

theorem main : H1 → H2 → OMA.R_RiemannZetaValues_irrational_odd_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 606
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_RiemannZetaValues_irrational_odd_R1_H3_R1_H2_R1_H2_R1
