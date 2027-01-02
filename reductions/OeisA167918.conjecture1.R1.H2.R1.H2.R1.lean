import OMAReductions.R_OeisA167918_conjecture1_R1_H2_R1

/-!
Refine H2 at M = 7880.
-/

namespace OMA.R_OeisA167918_conjecture1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ M : ℕ, 3940 < M → M ≤ 7880 → ∃ n : ℕ, M ≤ n ∧ 0 < n ∧ OeisA167918.S (OeisA167918.a n) = 2 * OeisA167918.S n

def H2 : Prop :=
  ∀ M : ℕ, 7880 < M → ∃ n : ℕ, M ≤ n ∧ 0 < n ∧ OeisA167918.S (OeisA167918.a n) = 2 * OeisA167918.S n

theorem main : H1 → H2 → OMA.R_OeisA167918_conjecture1_R1_H2_R1.H2 := by
  intro h1 h2 M hlo
  by_cases h : M ≤ 7880
  · exact h1 M hlo h
  · exact h2 M (Nat.lt_of_not_ge h)

end OMA.R_OeisA167918_conjecture1_R1_H2_R1_H2_R1
