import OMAReductions.R_oeis_a280074_R1_H2_R1

/-!
Refine H2 at m = 15629706728408103443370.
-/

namespace OMA.R_oeis_a280074_R1_H2_R1_H2_R1

open OMA.S_oeis_a280074
open ArithmeticFunction in

def H1 : Prop :=
  ∀ m : ℕ, 7814853364204051721685 < m → m ≤ 15629706728408103443370 → m ≤ 15629706728408103441368 → ¬ ∀ i < 8,
    (∃ p, (m + i).factorization p = 2) ∧ (∃ q, 3 ≤ (m + i).factorization q)

def H2 : Prop :=
  ∀ m : ℕ, 15629706728408103443370 < m → m ≤ 15629706728408103441368 → ¬ ∀ i < 8,
    (∃ p, (m + i).factorization p = 2) ∧ (∃ q, 3 ≤ (m + i).factorization q)

theorem main : H1 → H2 → OMA.R_oeis_a280074_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 15629706728408103443370
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a280074_R1_H2_R1_H2_R1
