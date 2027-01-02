import OMAReductions.R_OeisA228624_conjecture_2_R1_H1_R1

/-!
Refine H2 at n = 952.
-/

namespace OMA.R_OeisA228624_conjecture_2_R1_H1_R1_H2_R1

open Matrix

def H1 : Prop :=
  ∀ n : ℕ, 476 < n → n ≤ 952 → ∃ k ≤ n, n - k ≤ 2 * n.log2 ∧
    Matrix.det (fun i j : Fin k => if ∃ m ≤ i.val + j.val + 2, m ^ 3 = i.val + j.val + 2
      then (1 : ZMod 2) else 0) ≠ 0

def H2 : Prop :=
  ∀ n : ℕ, 952 < n → ∃ k ≤ n, n - k ≤ 2 * n.log2 ∧
    Matrix.det (fun i j : Fin k => if ∃ m ≤ i.val + j.val + 2, m ^ 3 = i.val + j.val + 2
      then (1 : ZMod 2) else 0) ≠ 0

theorem main : H1 → H2 → OMA.R_OeisA228624_conjecture_2_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 952
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA228624_conjecture_2_R1_H1_R1_H2_R1
