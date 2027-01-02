import OMAReductions.R_OeisA233864_conjecture_1_R2_H1_R1_H3_R1_H2_R1_H2_R1

/-!
Bisect H1 band (2000000000000000600, 4000000000000001200] at n = 3000000000000000900.
-/

namespace OMA.R_OeisA233864_conjecture_1_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 2000000000000000600 < n → n ≤ 3000000000000000900 → (2 * n - 1).Prime →
    2 ≤ ((Finset.Icc 2 (2 * n - 1)).filter fun p =>
      p.Prime ∧ (2 * (2 * n - 1) - p).Prime).card

def H2 : Prop :=
  ∀ n : ℕ, 3000000000000000900 < n → n ≤ 4000000000000001200 → (2 * n - 1).Prime →
    2 ≤ ((Finset.Icc 2 (2 * n - 1)).filter fun p =>
      p.Prime ∧ (2 * (2 * n - 1) - p).Prime).card

theorem main : H1 → H2 → OMA.R_OeisA233864_conjecture_1_R2_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 3000000000000000900
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA233864_conjecture_1_R2_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
