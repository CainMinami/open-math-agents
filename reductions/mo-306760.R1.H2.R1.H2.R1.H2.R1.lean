import OMAReductions.R_mo_306760_R1_H2_R1_H2_R1

/-!
Refine H2 at m = 600.
-/

namespace OMA.R_mo_306760_R1_H2_R1_H2_R1_H2_R1

open Finset OMA.S_mo_306760

def H1 : Prop :=
  ∀ m : ℕ, 300 < m → m ≤ 600 → Odd m → 3 ∣ m →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p * p ∣ m) →
    3 * nonunitaryDivisorSum m ≠ 2 * m

def H2 : Prop :=
  ∀ m : ℕ, 600 < m → Odd m → 3 ∣ m →
    (∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p * p ∣ m) →
    3 * nonunitaryDivisorSum m ≠ 2 * m

theorem main : H1 → H2 → OMA.R_mo_306760_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 600
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_mo_306760_R1_H2_R1_H2_R1_H2_R1
