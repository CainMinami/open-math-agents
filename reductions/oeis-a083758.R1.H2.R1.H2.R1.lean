import OMAReductions.R_oeis_a083758_R1_H2_R1

/-!
Refine H2 at p = 600.
-/

namespace OMA.R_oeis_a083758_R1_H2_R1_H2_R1

open OMA.S_oeis_a083758

def H1 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 600 → Nat.Prime p → p ≠ 2 → p ≠ 5 → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    Nat.Prime (concat10 (concatList (seqRev n).reverse) p)

def H2 : Prop :=
  ∀ p : ℕ, 600 < p → Nat.Prime p → p ≠ 2 → p ≠ 5 → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧
    Nat.Prime (concat10 (concatList (seqRev n).reverse) p)

theorem main : H1 → H2 → OMA.R_oeis_a083758_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 600
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a083758_R1_H2_R1_H2_R1
