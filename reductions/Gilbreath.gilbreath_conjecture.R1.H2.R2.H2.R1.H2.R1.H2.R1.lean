import OMAReductions.R_Gilbreath_gilbreath_conjecture_R1_H2_R2_H2_R1_H2_R1

/-!
Refine H2 at m = 604.
-/

namespace OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 302 < m → m ≤ 604 → ∀ t : ℕ, 0 < t → t < m ^ 2 + 2 → ∀ i : ℕ, 0 < i →
    i + m * (t + 1) ≤ (m + 1) * ((m + 1) ^ 2 + 2) →
    (∀ j ≤ m, Gilbreath.d (1 + m * t) (i + j) = 0 ∨
      Gilbreath.d (1 + m * t) (i + j) = 2 * (m ^ 2 + 3 - t)) →
    ∀ j ≤ m, Gilbreath.d (1 + m * t) (i + j) = Gilbreath.d (1 + m * t) i

def H2 : Prop :=
  ∀ m : ℕ, 604 < m → ∀ t : ℕ, 0 < t → t < m ^ 2 + 2 → ∀ i : ℕ, 0 < i →
    i + m * (t + 1) ≤ (m + 1) * ((m + 1) ^ 2 + 2) →
    (∀ j ≤ m, Gilbreath.d (1 + m * t) (i + j) = 0 ∨
      Gilbreath.d (1 + m * t) (i + j) = 2 * (m ^ 2 + 3 - t)) →
    ∀ j ≤ m, Gilbreath.d (1 + m * t) (i + j) = Gilbreath.d (1 + m * t) i

theorem main : H1 → H2 → OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 604
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_Gilbreath_gilbreath_conjecture_R1_H2_R2_H2_R1_H2_R1_H2_R1
