import OMAReductions.R_oeis_a345877_R1_H1_R1

/-!
Refine H2 at q = 602.
-/

namespace OMA.R_oeis_a345877_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, 301 < q → q ≤ 602 → Set.Infinite {n : ℕ | 1 ≤ n ∧ OMA.S_oeis_a345877.a 1 n = 8 * q}

def H2 : Prop :=
  ∀ q : ℕ, 602 < q → Set.Infinite {n : ℕ | 1 ≤ n ∧ OMA.S_oeis_a345877.a 1 n = 8 * q}

theorem main : H1 → H2 → OMA.R_oeis_a345877_R1_H1_R1.H2 := by
  intro h1 h2 q hlo
  by_cases h : q ≤ 602
  · exact h1 q hlo h
  · exact h2 q (Nat.lt_of_not_ge h)

end OMA.R_oeis_a345877_R1_H1_R1_H2_R1
