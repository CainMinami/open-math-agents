import OMAReductions.R_PollocksConjecture_pollock_tetrahedral_R3_H2_R1

/-!
Refine H2 at N = 78964.
-/

namespace OMA.R_PollocksConjecture_pollock_tetrahedral_R3_H2_R1_H2_R1

open PollocksConjecture

def H1 : Prop :=
  ∀ N : ℕ, 39482 < N → N ≤ 78964 → ∃ k c R x y : ℕ, x ≤ c ∧ y ≤ c + 1 ∧
      N = tetrahedral k + 2 * tetrahedral c + 2 * tetrahedral (c + 1) + R ∧
      R % (c + 1) = y ^ 2 % (c + 1) ∧
      (R + x ^ 2) % (c + 2) = 0 ∧
      R / ((c + 1) * (c + 2)) =
        ((c + 1) * x ^ 2 + (c + 2) * y ^ 2) / ((c + 1) * (c + 2))

def H2 : Prop :=
  ∀ N : ℕ, 78964 < N → ∃ k c R x y : ℕ, x ≤ c ∧ y ≤ c + 1 ∧
      N = tetrahedral k + 2 * tetrahedral c + 2 * tetrahedral (c + 1) + R ∧
      R % (c + 1) = y ^ 2 % (c + 1) ∧
      (R + x ^ 2) % (c + 2) = 0 ∧
      R / ((c + 1) * (c + 2)) =
        ((c + 1) * x ^ 2 + (c + 2) * y ^ 2) / ((c + 1) * (c + 2))

theorem main : H1 → H2 → OMA.R_PollocksConjecture_pollock_tetrahedral_R3_H2_R1.H2 := by
  intro h1 h2 N hlo
  by_cases h : N ≤ 78964
  · exact h1 N hlo h
  · exact h2 N (Nat.lt_of_not_ge h)

end OMA.R_PollocksConjecture_pollock_tetrahedral_R3_H2_R1_H2_R1
