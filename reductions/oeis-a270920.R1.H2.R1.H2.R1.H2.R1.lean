import OMAReductions.R_oeis_a270920_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 900.
-/

namespace OMA.R_oeis_a270920_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 900 → (∀ d m : ℕ, 0 < m → 8*n+1 = d^2*m → ¬ IsSquare (-2 : ZMod m)) →
    ∃ t : ℕ, ∃ z : ℤ, |z^5| ≤ n ∧ (n : ℤ) = t + z^5 ∧
      ∃ u v : ℕ, 1 < u ∧ 0 < v ∧ 8*t+1 = u^2 + 2*v^2

def H2 : Prop :=
  ∀ n : ℕ, 900 < n → (∀ d m : ℕ, 0 < m → 8*n+1 = d^2*m → ¬ IsSquare (-2 : ZMod m)) →
    ∃ t : ℕ, ∃ z : ℤ, |z^5| ≤ n ∧ (n : ℤ) = t + z^5 ∧
      ∃ u v : ℕ, 1 < u ∧ 0 < v ∧ 8*t+1 = u^2 + 2*v^2

theorem main : H1 → H2 → OMA.R_oeis_a270920_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 900
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a270920_R1_H2_R1_H2_R1_H2_R1
