import OMAReductions.R_oeis_a263267_R1_H2_R4_H1_R1

/-!
Refine H2 at K = 600.
-/

namespace OMA.R_oeis_a263267_R1_H2_R4_H1_R1_H2_R1

open OMA.S_oeis_a263267

def H1 : Prop :=
  ∀ K : ℕ, 300 < K → K ≤ 600 → ∃ z B : ℕ, K < z ∧
    ∀ m : ℕ, B < m → ∃ j ≤ m, A049820^[j] m = z

def H2 : Prop :=
  ∀ K : ℕ, 600 < K → ∃ z B : ℕ, K < z ∧
    ∀ m : ℕ, B < m → ∃ j ≤ m, A049820^[j] m = z

theorem main : H1 → H2 → OMA.R_oeis_a263267_R1_H2_R4_H1_R1.H2 := by
  intro h1 h2 K hlo
  by_cases h : K ≤ 600
  · exact h1 K hlo h
  · exact h2 K (Nat.lt_of_not_ge h)

end OMA.R_oeis_a263267_R1_H2_R4_H1_R1_H2_R1
