import OMAReductions.R_oeis_a090920_R1_H2_R1

/-!
Refine H2 at n = 6000.
-/

namespace OMA.R_oeis_a090920_R1_H2_R1_H2_R1

open OMA.S_oeis_a090920

def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → n ≤ 6000 → ∃ k : ℕ, 1 ≤ k ∧ k % n = 1 ∧ k < n ^ 2 ∧ k % 10 ∈ ({1, 3, 7, 9} : Finset ℕ) ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q ^ 2 ≤ concat n k → ¬ q ∣ concat n k)

def H2 : Prop :=
  ∀ n : ℕ, 6000 < n → ∃ k : ℕ, 1 ≤ k ∧ k % n = 1 ∧ k < n ^ 2 ∧ k % 10 ∈ ({1, 3, 7, 9} : Finset ℕ) ∧
      (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q ^ 2 ≤ concat n k → ¬ q ∣ concat n k)

theorem main : H1 → H2 → OMA.R_oeis_a090920_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 6000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a090920_R1_H2_R1_H2_R1
