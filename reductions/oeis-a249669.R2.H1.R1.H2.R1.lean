import OMAReductions.R_oeis_a249669_R2_H1_R1

/-!
Refine H2 at n = 602.
-/

namespace OMA.R_oeis_a249669_R2_H1_R1_H2_R1

open OMA.S_oeis_a249669

def H1 : Prop :=
  ∀ n : ℕ, 301 < n → n ≤ 602 → Even n →
    pr (n + 1) ≤ ⌊(pr n : ℝ) ^ (1 + 1 / (n : ℝ))⌋₊

def H2 : Prop :=
  ∀ n : ℕ, 602 < n → Even n →
    pr (n + 1) ≤ ⌊(pr n : ℝ) ^ (1 + 1 / (n : ℝ))⌋₊

theorem main : H1 → H2 → OMA.R_oeis_a249669_R2_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 602
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a249669_R2_H1_R1_H2_R1
