import OMAReductions.R_mo_509519_R2_H2_R1

/-!
Refine H2 at i = 600.
-/

namespace OMA.R_mo_509519_R2_H2_R1_H2_R1

open OMA.S_mo_509519 (gap IsRecord)

def H1 : Prop :=
  ∀ i : ℕ, 300 < i → i ≤ 600 → 1000 < Nat.nth Nat.Prime i → IsRecord i → gap (i + 1) ≤ gap i

def H2 : Prop :=
  ∀ i : ℕ, 600 < i → 1000 < Nat.nth Nat.Prime i → IsRecord i → gap (i + 1) ≤ gap i

theorem main : H1 → H2 → OMA.R_mo_509519_R2_H2_R1.H2 := by
  intro h1 h2 i hlo
  by_cases h : i ≤ 600
  · exact h1 i hlo h
  · exact h2 i (Nat.lt_of_not_ge h)

end OMA.R_mo_509519_R2_H2_R1_H2_R1
