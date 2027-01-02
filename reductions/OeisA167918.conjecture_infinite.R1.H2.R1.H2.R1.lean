import OMAReductions.R_OeisA167918_conjecture_infinite_R1_H2_R1

/-!
Refine H2 at n = 4600.
-/

namespace OMA.R_OeisA167918_conjecture_infinite_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 2300 < n → n ≤ 4600 → ∃ k : ℕ, n < k ∧ OeisA167918.S n ∣ OeisA167918.S k

def H2 : Prop :=
  ∀ n : ℕ, 4600 < n → ∃ k : ℕ, n < k ∧ OeisA167918.S n ∣ OeisA167918.S k

theorem main : H1 → H2 → OMA.R_OeisA167918_conjecture_infinite_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 4600
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA167918_conjecture_infinite_R1_H2_R1_H2_R1
