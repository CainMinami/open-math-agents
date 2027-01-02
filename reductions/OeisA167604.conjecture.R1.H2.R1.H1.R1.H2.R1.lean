import OMAReductions.R_OeisA167604_conjecture_R1_H2_R1_H1_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_OeisA167604_conjecture_R1_H2_R1_H1_R1_H2_R1

open OeisA167604

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 600 → p.Prime → (∀ n : ℕ, ¬ p ∣ product n) →
    ¬ IsSquare (-1 : ZMod p) → ∃ i : ℕ, ¬ IsSquare (a (i + 1) : ZMod p)

def H2 : Prop :=
  ∀ p : ℕ, 600 < p → p.Prime → (∀ n : ℕ, ¬ p ∣ product n) →
    ¬ IsSquare (-1 : ZMod p) → ∃ i : ℕ, ¬ IsSquare (a (i + 1) : ZMod p)

theorem main : H1 → H2 → OMA.R_OeisA167604_conjecture_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 600
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_OeisA167604_conjecture_R1_H2_R1_H1_R1_H2_R1
