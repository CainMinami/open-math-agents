import OMAReductions.R_oeis_a283273_R1_H2_R2_H1_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a283273_R1_H2_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1200 → n % 4 ≠ 0 → n % 8 ≠ 7 →
    ∃ s t a b : ℤ, (s = t^2 ∨ s = 2*t^2) ∧
      14*(n:ℤ) = s^2 + 3*a^2 + 2*a*b + 5*b^2

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → n % 4 ≠ 0 → n % 8 ≠ 7 →
    ∃ s t a b : ℤ, (s = t^2 ∨ s = 2*t^2) ∧
      14*(n:ℤ) = s^2 + 3*a^2 + 2*a*b + 5*b^2

theorem main : H1 → H2 → OMA.R_oeis_a283273_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a283273_R1_H2_R2_H1_R1_H2_R1
