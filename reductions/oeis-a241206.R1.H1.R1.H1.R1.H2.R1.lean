import OMAReductions.R_oeis_a241206_R1_H1_R1_H1_R1

/-!
Refine H2 at k = 604.
-/

namespace OMA.R_oeis_a241206_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a241206

def H1 : Prop :=
  ∀ k : ℕ, 302 < k → k ≤ 604 → (∀ a : ℕ, (a = 1 ∨ a = 7) → ¬ ((Nat.ofDigits 10 (List.replicate k a ++ [9]))).Prime) →
    ∃ j d : ℕ, j < k ∧ 1 ≤ d ∧ d ≤ 8 ∧ ((10^(k+1)-(1+d*10^j))).Prime

def H2 : Prop :=
  ∀ k : ℕ, 604 < k → (∀ a : ℕ, (a = 1 ∨ a = 7) → ¬ ((Nat.ofDigits 10 (List.replicate k a ++ [9]))).Prime) →
    ∃ j d : ℕ, j < k ∧ 1 ≤ d ∧ d ≤ 8 ∧ ((10^(k+1)-(1+d*10^j))).Prime

theorem main : H1 → H2 → OMA.R_oeis_a241206_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 604
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a241206_R1_H1_R1_H1_R1_H2_R1
