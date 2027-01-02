import OMAReductions.R_oeis_a338263_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 600.
-/

namespace OMA.R_oeis_a338263_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 600 → m % 8 = 7 → 2000 < m → (¬ ∃ r u d : ℕ, 7 * u ≤ 3 * r^2 ∧
      m = d^2 * (2 + (3 * r^2 - 7 * u)^2 + (3 * u)^2)) → m % 16 = 15 →
    ∀ t ∈ ({m, 4*m} : Finset ℕ),
      ∃ w x y z : ℕ, t = 2*w^2 + x^2 + y^2 + z^2 ∧
        IsSquare (w * (3*x + 7*y + 10*z)) ∧
        (IsSquare w ∨ IsSquare x ∨ IsSquare y ∨ IsSquare z)

def H2 : Prop :=
  ∀ m : ℕ, 600 < m → m % 8 = 7 → 2000 < m → (¬ ∃ r u d : ℕ, 7 * u ≤ 3 * r^2 ∧
      m = d^2 * (2 + (3 * r^2 - 7 * u)^2 + (3 * u)^2)) → m % 16 = 15 →
    ∀ t ∈ ({m, 4*m} : Finset ℕ),
      ∃ w x y z : ℕ, t = 2*w^2 + x^2 + y^2 + z^2 ∧
        IsSquare (w * (3*x + 7*y + 10*z)) ∧
        (IsSquare w ∨ IsSquare x ∨ IsSquare y ∨ IsSquare z)

theorem main : H1 → H2 → OMA.R_oeis_a338263_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 600
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a338263_R1_H2_R1_H2_R1_H2_R1_H2_R1
