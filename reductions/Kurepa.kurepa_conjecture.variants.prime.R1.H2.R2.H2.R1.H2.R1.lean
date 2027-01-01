import OMAReductions.R_Kurepa_kurepa_conjecture_variants_prime_R1_H2_R2_H2_R1

/-!
Refine H2 at p = 202000.
-/

namespace OMA.R_Kurepa_kurepa_conjecture_variants_prime_R1_H2_R2_H2_R1_H2_R1

open Kurepa

def H1 : Prop :=
  ∀ p : ℕ, 101000 < p → p ≤ 202000 → p.Prime → left_factorial p % p ≠ 0

def H2 : Prop :=
  ∀ p : ℕ, 202000 < p → p.Prime → left_factorial p % p ≠ 0

theorem main : H1 → H2 → OMA.R_Kurepa_kurepa_conjecture_variants_prime_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 202000
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_Kurepa_kurepa_conjecture_variants_prime_R1_H2_R2_H2_R1_H2_R1
