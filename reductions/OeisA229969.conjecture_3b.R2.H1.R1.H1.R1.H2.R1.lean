import OMAReductions.R_OeisA229969_conjecture_3b_R2_H1_R1_H1_R1

/-!
Refine H2 at n = 606.
-/

namespace OMA.R_OeisA229969_conjecture_3b_R2_H1_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 303 < n → n ≤ 606 → 3 ∣ n →
    ∃ x y z : ℕ, x ∈ ({1,2,3} : Finset ℕ) ∧ 0 < y ∧ y ≤ z ∧ x+y+z = n ∧
      (2*y+1).Prime ∧ (2*z+1).Prime ∧ 2*x*y*z+1 < (2*x*y*z+1).minFac ^ 3

def H2 : Prop :=
  ∀ n : ℕ, 606 < n → 3 ∣ n →
    ∃ x y z : ℕ, x ∈ ({1,2,3} : Finset ℕ) ∧ 0 < y ∧ y ≤ z ∧ x+y+z = n ∧
      (2*y+1).Prime ∧ (2*z+1).Prime ∧ 2*x*y*z+1 < (2*x*y*z+1).minFac ^ 3

theorem main : H1 → H2 → OMA.R_OeisA229969_conjecture_3b_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 606
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA229969_conjecture_3b_R2_H1_R1_H1_R1_H2_R1
