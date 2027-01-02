import OMAReductions.R_oeis_a357735_R1_H2_R1_H1_R1

/-!
Refine H2 at n = 602.
-/

namespace OMA.R_oeis_a357735_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a357735

def H1 : Prop :=
  ∀ n : ℕ, 301 < n → n ≤ 602 → Odd (a n) → IsPrimePow (a n) →
    ∀ u : ℕ, IsGreatest {x : ℕ | Odd x ∧ IsPrimePow x ∧ x < a n} u →
      ∃ j : ℕ, 1 ≤ j ∧ a j = u

def H2 : Prop :=
  ∀ n : ℕ, 602 < n → Odd (a n) → IsPrimePow (a n) →
    ∀ u : ℕ, IsGreatest {x : ℕ | Odd x ∧ IsPrimePow x ∧ x < a n} u →
      ∃ j : ℕ, 1 ≤ j ∧ a j = u

theorem main : H1 → H2 → OMA.R_oeis_a357735_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 602
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a357735_R1_H2_R1_H1_R1_H2_R1
