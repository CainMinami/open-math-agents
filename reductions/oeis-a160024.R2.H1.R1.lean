import OMAReductions.R_oeis_a160024_R2
import Mathlib

/-!
Threshold split for H1 of oeis-a160024.R2 at k = 11.
For k ≤ 11 take X = 43: the 12 primes 3, 5, 7, 11, 13, 19, 23, 29, 31, 37, 41, 43 all
satisfy p < minFac (p ^ 4 + 14722) (checked by norm_num). The leftover is the same
statement for k > 11.
-/

namespace OMA.R_oeis_a160024_R2_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 11 → ∃ X : ℕ, k <
    ((Finset.Iic X).filter fun p => 2 < p ∧ p.Prime ∧ p < (p ^ 4 + 14722).minFac).card

def H2 : Prop :=
  ∀ k : ℕ, 11 < k → ∃ X : ℕ, k <
    ((Finset.Iic X).filter fun p => 2 < p ∧ p.Prime ∧ p < (p ^ 4 + 14722).minFac).card

theorem H1_holds : H1 := by
  intro k hk
  refine ⟨43, ?_⟩
  have hS : ({3, 5, 7, 11, 13, 19, 23, 29, 31, 37, 41, 43} : Finset ℕ) ⊆
      (Finset.Iic 43).filter fun p => 2 < p ∧ p.Prime ∧ p < (p ^ 4 + 14722).minFac := by
    intro p hp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Finset.mem_filter, Finset.mem_Iic] <;> norm_num
  exact lt_of_le_of_lt hk (lt_of_lt_of_le (by decide +kernel) (Finset.card_le_card hS))

theorem main : H1 → H2 → OMA.R_oeis_a160024_R2.H1 := by
  intro h1 h2 k
  rcases Nat.lt_or_ge 11 k with h | h
  · exact h2 k h
  · exact h1 k h

end OMA.R_oeis_a160024_R2_H1_R1
