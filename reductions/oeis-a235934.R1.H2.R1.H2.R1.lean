import OMAReductions.R_oeis_a235934_R1_H2_R1

/-!
Refine H2 at N = 600.
-/

namespace OMA.R_oeis_a235934_R1_H2_R1_H2_R1

open OMA.S_oeis_a235934

def H1 : Prop :=
  ∀ N : ℕ, 300 < N → N ≤ 600 → ∃ p : ℕ, N ≤ p ∧ p ∈ S

def H2 : Prop :=
  ∀ N : ℕ, 600 < N → ∃ p : ℕ, N ≤ p ∧ p ∈ S

theorem main : H1 → H2 → OMA.R_oeis_a235934_R1_H2_R1.H2 := by
  intro h1 h2 N hlo
  by_cases h : N ≤ 600
  · exact h1 N hlo h
  · exact h2 N (Nat.lt_of_not_ge h)

end OMA.R_oeis_a235934_R1_H2_R1_H2_R1
