import OMAReductions.R_oeis_a251865_R1_H3_R1

/-!
Refine H2 at m = 600.
-/

namespace OMA.R_oeis_a251865_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 600 → ¬ IsSquare m → m % 8 ≠ 3 → m % 8 ≠ 5 →
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ orderOf (m : ZMod (p ^ 2)) = p * (p - 1)

def H2 : Prop :=
  ∀ m : ℕ, 600 < m → ¬ IsSquare m → m % 8 ≠ 3 → m % 8 ≠ 5 →
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ orderOf (m : ZMod (p ^ 2)) = p * (p - 1)

theorem main : H1 → H2 → OMA.R_oeis_a251865_R1_H3_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 600
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a251865_R1_H3_R1_H2_R1
