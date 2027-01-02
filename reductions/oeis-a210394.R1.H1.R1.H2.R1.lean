import OMAReductions.R_oeis_a210394_R1_H1_R1

/-!
Refine H2 at n = 608.
-/

namespace OMA.R_oeis_a210394_R1_H1_R1_H2_R1

open OMA.S_oeis_a210394

def H1 : Prop :=
  ∀ n : ℕ, 304 < n → n ≤ 608 → ∃ p : ℕ, p.Prime ∧ S (n - 1) < p ∧ p ≤ S n ∧
    ∀ i j : ℕ, 1 ≤ i → i < j → j < n → ¬ p ∣ (S i).factorial + (S j).factorial

def H2 : Prop :=
  ∀ n : ℕ, 608 < n → ∃ p : ℕ, p.Prime ∧ S (n - 1) < p ∧ p ≤ S n ∧
    ∀ i j : ℕ, 1 ≤ i → i < j → j < n → ¬ p ∣ (S i).factorial + (S j).factorial

theorem main : H1 → H2 → OMA.R_oeis_a210394_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 608
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a210394_R1_H1_R1_H2_R1
