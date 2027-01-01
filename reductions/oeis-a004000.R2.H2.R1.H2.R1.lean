import OMAReductions.R_oeis_a004000_R2_H2_R1

/-!
Refine H2 at m = 4000.
-/

namespace OMA.R_oeis_a004000_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ m : ℕ, 2000 < m → m ≤ 4000 → (∃ i j : ℕ, (OMA.S_oeis_a004000.rats)^[i] m = (OMA.S_oeis_a004000.rats)^[j] 1) ∨
      (∃ i p : ℕ, 0 < p ∧ (OMA.S_oeis_a004000.rats)^[i + p] m = (OMA.S_oeis_a004000.rats)^[i] m)

def H2 : Prop :=
  ∀ m : ℕ, 4000 < m → (∃ i j : ℕ, (OMA.S_oeis_a004000.rats)^[i] m = (OMA.S_oeis_a004000.rats)^[j] 1) ∨
      (∃ i p : ℕ, 0 < p ∧ (OMA.S_oeis_a004000.rats)^[i + p] m = (OMA.S_oeis_a004000.rats)^[i] m)

theorem main : H1 → H2 → OMA.R_oeis_a004000_R2_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 4000
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a004000_R2_H2_R1_H2_R1
