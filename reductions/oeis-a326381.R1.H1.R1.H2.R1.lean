import OMAReductions.R_oeis_a326381_R1_H1_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_oeis_a326381_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 600 → (p.Prime ∧ _root_.OMA.S_oeis_a326381.IsTerm p) → (p = 31 ∨ p = 8191)

def H2 : Prop :=
  ∀ p : ℕ, 600 < p → (p.Prime ∧ _root_.OMA.S_oeis_a326381.IsTerm p) → (p = 31 ∨ p = 8191)

theorem main : H1 → H2 → OMA.R_oeis_a326381_R1_H1_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 600
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a326381_R1_H1_R1_H2_R1
