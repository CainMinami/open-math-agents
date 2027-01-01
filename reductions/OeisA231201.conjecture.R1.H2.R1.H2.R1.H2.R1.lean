import OMAReductions.R_OeisA231201_conjecture_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 658.
-/

namespace OMA.R_OeisA231201_conjecture_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 329 < m → m ≤ 658 → ∃ k j : ℕ, ∃ e : Fin 2,
      m = k + 3 * j + (e : ℕ) ∧
      (4 ^ (k + 1) + (6 * j + 1 + 2 * (e : ℕ))).Prime

def H2 : Prop :=
  ∀ m : ℕ, 658 < m → ∃ k j : ℕ, ∃ e : Fin 2,
      m = k + 3 * j + (e : ℕ) ∧
      (4 ^ (k + 1) + (6 * j + 1 + 2 * (e : ℕ))).Prime

theorem main : H1 → H2 → OMA.R_OeisA231201_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 658
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_OeisA231201_conjecture_R1_H2_R1_H2_R1_H2_R1
