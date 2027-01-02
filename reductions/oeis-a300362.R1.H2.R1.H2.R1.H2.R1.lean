import OMAReductions.R_oeis_a300362_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 600.
-/

namespace OMA.R_oeis_a300362_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a300362 OMA.R_oeis_a300362_R1

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 600 → n ∉ ({0, 7, 9, 14, 19, 22, 26, 34, 41} : Finset ℕ) →
    n ∉ ({1, 2, 3, 5, 10, 11, 13, 15} : Finset ℕ) →
    (Squarefree n ∨ ∃ p m : ℕ, p.Prime ∧ 2 < p ∧ n = p*p*m ∧
      (m ∈ ({7, 14, 19, 22, 26, 34, 41} : Finset ℕ) ∨
       m ∈ ({1, 2, 3, 5, 10, 11, 13, 15} : Finset ℕ)) ∧
      (m = 7 → p % 4 = 3)) → 1 < a n

def H2 : Prop :=
  ∀ n : ℕ, 600 < n → n ∉ ({0, 7, 9, 14, 19, 22, 26, 34, 41} : Finset ℕ) →
    n ∉ ({1, 2, 3, 5, 10, 11, 13, 15} : Finset ℕ) →
    (Squarefree n ∨ ∃ p m : ℕ, p.Prime ∧ 2 < p ∧ n = p*p*m ∧
      (m ∈ ({7, 14, 19, 22, 26, 34, 41} : Finset ℕ) ∨
       m ∈ ({1, 2, 3, 5, 10, 11, 13, 15} : Finset ℕ)) ∧
      (m = 7 → p % 4 = 3)) → 1 < a n

theorem main : H1 → H2 → OMA.R_oeis_a300362_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a300362_R1_H2_R1_H2_R1_H2_R1
