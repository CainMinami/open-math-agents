import OMAReductions.R_oeis_a225775_R1_H2_R1

/-!
Refine H2 at k = 600.
-/

namespace OMA.R_oeis_a225775_R1_H2_R1_H2_R1

open OMA.S_oeis_a225775

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 600 → (∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ antisigma n = k ∧ antisigma m = k) → (∃ x : ℕ, 1 ≤ x ∧ antisigma x = k ∧ antisigma (x + 1) = k)

def H2 : Prop :=
  ∀ k : ℕ, 600 < k → (∃ n m : ℕ, 1 ≤ n ∧ 1 ≤ m ∧ n ≠ m ∧ antisigma n = k ∧ antisigma m = k) → (∃ x : ℕ, 1 ≤ x ∧ antisigma x = k ∧ antisigma (x + 1) = k)

theorem main : H1 → H2 → OMA.R_oeis_a225775_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 600
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a225775_R1_H2_R1_H2_R1
