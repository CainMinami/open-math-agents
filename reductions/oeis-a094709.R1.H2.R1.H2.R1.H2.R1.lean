import OMAReductions.R_oeis_a094709_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 612.
-/

namespace OMA.R_oeis_a094709_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 306 < n → n ≤ 612 → ∃ k : ℕ, k < OMA.S_oeis_a094709.primorial n ∧ (OMA.S_oeis_a094709.primorial n - k).Prime ∧ (OMA.S_oeis_a094709.primorial n + k).Prime

def H2 : Prop :=
  ∀ n : ℕ, 612 < n → ∃ k : ℕ, k < OMA.S_oeis_a094709.primorial n ∧ (OMA.S_oeis_a094709.primorial n - k).Prime ∧ (OMA.S_oeis_a094709.primorial n + k).Prime

theorem main : H1 → H2 → OMA.R_oeis_a094709_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 612
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a094709_R1_H2_R1_H2_R1_H2_R1
