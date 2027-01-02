import OMAReductions.R_oeis_a050412_R1_H2_R2_H1_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a050412_R1_H2_R2_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → n < 509203 → Odd n → n % 3 = 1 → n ≠ 1 →
    ∃ j : ℕ, Nat.Prime (n * (4 ^ j * 2) - 1)

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → n < 509203 → Odd n → n % 3 = 1 → n ≠ 1 →
    ∃ j : ℕ, Nat.Prime (n * (4 ^ j * 2) - 1)

theorem main : H1 → H2 → OMA.R_oeis_a050412_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a050412_R1_H2_R2_H1_R1_H2_R1
