import OMAReductions.R_oeis_a392329_R1_H1_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a392329_R1_H1_R1_H2_R1

open OMA.S_oeis_a392329

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → p % 6 = 1 → ∀ i j : ℕ,
    i < j → g^[i] p = g^[j] p →
      ∃ t : ℕ, i ≤ t ∧ t < j ∧ 0 < g^[t] p ∧ g^[t] p ≤ 47

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → p % 6 = 1 → ∀ i j : ℕ,
    i < j → g^[i] p = g^[j] p →
      ∃ t : ℕ, i ≤ t ∧ t < j ∧ 0 < g^[t] p ∧ g^[t] p ≤ 47

theorem main : H1 → H2 → OMA.R_oeis_a392329_R1_H1_R1.H2 := by
  intro h1 h2 p
  by_cases h : p ≤ 300
  · exact h1 p h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a392329_R1_H1_R1_H2_R1
