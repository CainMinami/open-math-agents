import OMAReductions.R_oeis_a217500_R1_H2_R1_H2_R1

/-!
Refine H2 at p = 6030.
-/

namespace OMA.R_oeis_a217500_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a217500

def H1 : Prop :=
  ∀ p : ℕ, 3015 < p → p ≤ 6030 → p.Prime → p % 3 = 2 → ¬ (2 * p + 1).Prime →
    (∃ y : ℕ, y ^ 2 = 2 * p + 1299) →
    ((fun x : ℕ => (x ^ 2 + (2 ^ p - 1) - 2) % (2 ^ p - 1))^[p - 2]) 4 ≠ 0

def H2 : Prop :=
  ∀ p : ℕ, 6030 < p → p.Prime → p % 3 = 2 → ¬ (2 * p + 1).Prime →
    (∃ y : ℕ, y ^ 2 = 2 * p + 1299) →
    ((fun x : ℕ => (x ^ 2 + (2 ^ p - 1) - 2) % (2 ^ p - 1))^[p - 2]) 4 ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a217500_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 6030
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a217500_R1_H2_R1_H2_R1_H2_R1
