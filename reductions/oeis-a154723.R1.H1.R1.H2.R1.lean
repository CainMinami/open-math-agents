import OMAReductions.R_oeis_a154723_R1_H1_R1

/-!
Refine H2 at n = 6002.
-/

namespace OMA.R_oeis_a154723_R1_H1_R1_H2_R1

open OMA.S_oeis_a154723

def H1 : Prop :=
  ∀ n : ℕ, 3001 < n → n ≤ 6002 → n % 3 = 2 →
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 6002 < n → n % 3 = 2 →
    ∃ a b : ℕ, IsNoncomposite a ∧ IsNoncomposite b ∧ a < n ∧ n < b ∧ a + b = 2 * n

theorem main : H1 → H2 → OMA.R_oeis_a154723_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 6002
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a154723_R1_H1_R1_H2_R1
