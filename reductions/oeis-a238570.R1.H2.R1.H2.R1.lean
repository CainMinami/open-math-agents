import OMAReductions.R_oeis_a238570_R1_H2_R1

/-!
Refine H2 at n = 720.
-/

namespace OMA.R_oeis_a238570_R1_H2_R1_H2_R1

open OMA.S_oeis_a238570

def H1 : Prop :=
  ∀ n : ℕ, 360 < n → n ≤ 720 → (1 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧
    (Nat.primeCounting ((k + 1) ^ 2) - Nat.primeCounting (k ^ 2)).Prime ∧
    (Nat.primeCounting (n ^ 2) - Nat.primeCounting (k ^ 2)).Prime)

def H2 : Prop :=
  ∀ n : ℕ, 720 < n → (1 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧
    (Nat.primeCounting ((k + 1) ^ 2) - Nat.primeCounting (k ^ 2)).Prime ∧
    (Nat.primeCounting (n ^ 2) - Nat.primeCounting (k ^ 2)).Prime)

theorem main : H1 → H2 → OMA.R_oeis_a238570_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 720
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a238570_R1_H2_R1_H2_R1
