import OMAReductions.R_oeis_a386850_R1_H2_R1

/-!
Refine H2 at n = 604.
-/

namespace OMA.R_oeis_a386850_R1_H2_R1_H2_R1

open OMA.S_oeis_a386850

def H1 : Prop :=
  ∀ n : ℕ, 302 < n → n ≤ 604 → ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ (n - 1) * (2 * n - 1) ∧
      Irreducible ((P n).map (algebraMap ℤ (ZMod p)))

def H2 : Prop :=
  ∀ n : ℕ, 604 < n → ∃ p : ℕ, Nat.Prime p ∧ n < p ∧ p ≤ (n - 1) * (2 * n - 1) ∧
      Irreducible ((P n).map (algebraMap ℤ (ZMod p)))

theorem main : H1 → H2 → OMA.R_oeis_a386850_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 604
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a386850_R1_H2_R1_H2_R1
