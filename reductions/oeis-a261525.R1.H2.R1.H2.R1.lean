import OMAReductions.R_oeis_a261525_R1_H2_R1

/-!
Refine H2 at n = 644.
-/

namespace OMA.R_oeis_a261525_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 322 < n → n ≤ 644 → ∃ m : ℕ, 1 ≤ m ∧ Nat.nth Nat.Prime (m - 1) + 2 * n = Nat.nth Nat.Prime (m + 1)

def H2 : Prop :=
  ∀ n : ℕ, 644 < n → ∃ m : ℕ, 1 ≤ m ∧ Nat.nth Nat.Prime (m - 1) + 2 * n = Nat.nth Nat.Prime (m + 1)

theorem main : H1 → H2 → OMA.R_oeis_a261525_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 644
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a261525_R1_H2_R1_H2_R1
