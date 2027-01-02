import OMAReductions.R_OeisA250131_conjecture_1_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 4074324.
-/

namespace OMA.R_OeisA250131_conjecture_1_R1_H2_R1_H2_R1_H2_R1

open OeisA250131

def H1 : Prop :=
  ∀ n : ℕ, 2037162 < n → n ≤ 4074324 → 1009 ≤ (b n).minFac →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ b n ∧ q ∣ b n) →
    ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ (b j).Prime ∧ b j ∣ b n

def H2 : Prop :=
  ∀ n : ℕ, 4074324 < n → 1009 ≤ (b n).minFac →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ b n ∧ q ∣ b n) →
    ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ (b j).Prime ∧ b j ∣ b n

theorem main : H1 → H2 → OMA.R_OeisA250131_conjecture_1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 4074324
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA250131_conjecture_1_R1_H2_R1_H2_R1_H2_R1
