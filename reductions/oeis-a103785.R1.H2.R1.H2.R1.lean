import OMAReductions.R_oeis_a103785_R1_H2_R1

/-!
Refine H2 at n = 40.
-/

namespace OMA.R_oeis_a103785_R1_H2_R1_H2_R1

open OMA.S_oeis_a103785

def H1 : Prop :=
  ∀ n : ℕ, 20 < n → n ≤ 40 → ∃ k : ℕ, k < 2^(n-1) ∧
    ((∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) / a019565 k + a019565 k).Prime

def H2 : Prop :=
  ∀ n : ℕ, 40 < n → ∃ k : ℕ, k < 2^(n-1) ∧
    ((∏ i ∈ Finset.range n, Nat.nth Nat.Prime i) / a019565 k + a019565 k).Prime

theorem main : H1 → H2 → OMA.R_oeis_a103785_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 40
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a103785_R1_H2_R1_H2_R1
