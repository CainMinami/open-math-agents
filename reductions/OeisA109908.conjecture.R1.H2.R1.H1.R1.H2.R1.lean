import OMAReductions.R_OeisA109908_conjecture_R1_H2_R1_H1_R1

/-!
Refine H2 at m = 600.
-/

namespace OMA.R_OeisA109908_conjecture_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 600 → 128 < 2*m → ¬ (8*m-5).Prime → ¬ (16*m-17).Prime →
    ∃ s < m, ∀ q : ℕ, q.Prime → q < 2*m →
      ((2*s)^2+1) % q ≠ (2*m)^2 % q

def H2 : Prop :=
  ∀ m : ℕ, 600 < m → 128 < 2*m → ¬ (8*m-5).Prime → ¬ (16*m-17).Prime →
    ∃ s < m, ∀ q : ℕ, q.Prime → q < 2*m →
      ((2*s)^2+1) % q ≠ (2*m)^2 % q

theorem main : H1 → H2 → OMA.R_OeisA109908_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 600
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_OeisA109908_conjecture_R1_H2_R1_H1_R1_H2_R1
