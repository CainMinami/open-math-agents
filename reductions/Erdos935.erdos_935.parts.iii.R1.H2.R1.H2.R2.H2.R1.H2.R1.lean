import OMAReductions.R_Erdos935_erdos_935_parts_iii_R1_H2_R1_H2_R2_H2_R1

/-!
Refine H2 at C = 602.
-/

namespace OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1_H2_R2_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ C : ℕ, 301 < C → C ≤ 602 → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
    C * (r + 1)^3 ≤ (∏ p ∈ ((r + 1) * (2*r + 1) * (2*r + 3)).primeFactors, p) ^ 2

def H2 : Prop :=
  ∀ C : ℕ, 602 < C → ∃ R : ℕ, ∀ r : ℕ, R ≤ r →
    C * (r + 1)^3 ≤ (∏ p ∈ ((r + 1) * (2*r + 1) * (2*r + 3)).primeFactors, p) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 C hlo
  by_cases h : C ≤ 602
  · exact h1 C hlo h
  · exact h2 C (Nat.lt_of_not_ge h)

end OMA.R_Erdos935_erdos_935_parts_iii_R1_H2_R1_H2_R2_H2_R1_H2_R1
