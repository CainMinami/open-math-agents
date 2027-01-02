import OMAReductions.R_oeis_a235987_R1_H1_R1

/-!
Refine H2 at n = 676.
-/

namespace OMA.R_oeis_a235987_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 338 < n → n ≤ 676 → ∃ j : ℕ, j + 1 < n ∧
      OMA.S_oeis_a235987.PrimRootTwo (Nat.nth Nat.Prime j + Nat.totient (n - (j + 1))) ∧
      (2 * (Nat.nth Nat.Prime j + Nat.totient (n - (j + 1))) + 1).Prime

def H2 : Prop :=
  ∀ n : ℕ, 676 < n → ∃ j : ℕ, j + 1 < n ∧
      OMA.S_oeis_a235987.PrimRootTwo (Nat.nth Nat.Prime j + Nat.totient (n - (j + 1))) ∧
      (2 * (Nat.nth Nat.Prime j + Nat.totient (n - (j + 1))) + 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a235987_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 676
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a235987_R1_H1_R1_H2_R1
