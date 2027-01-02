import OMAReductions.R_Erdos242_erdos_242_variants_schinzel_generalization_R2_H1_R1_H2_R1

/-!
Refine H2 at a = 610.
-/

namespace OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ a : ℕ, 305 < a → a ≤ 610 → ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p →
    (∀ d : ℕ, d ∣ p + 1 → d < p + 1 → ¬ a ∣ p + d) →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (a / p : ℚ) = 1 / x + 1 / y + 1 / z

def H2 : Prop :=
  ∀ a : ℕ, 610 < a → ∃ P : ℕ, ∀ p : ℕ, p.Prime → P ≤ p →
    (∀ d : ℕ, d ∣ p + 1 → d < p + 1 → ¬ a ∣ p + d) →
    ∃ x y z : ℕ, 1 ≤ x ∧ x < y ∧ y < z ∧ (a / p : ℚ) = 1 / x + 1 / y + 1 / z

theorem main : H1 → H2 → OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 a hlo
  by_cases h : a ≤ 610
  · exact h1 a hlo h
  · exact h2 a (Nat.lt_of_not_ge h)

end OMA.R_Erdos242_erdos_242_variants_schinzel_generalization_R2_H1_R1_H2_R1_H2_R1
