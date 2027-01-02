import OMAReductions.R_OeisA238568_conjecture_3_R1_H2_R1_H1_R1

/-!
Refine H2 at x = 8550.
-/

namespace OMA.R_OeisA238568_conjecture_3_R1_H2_R1_H1_R1_H2_R1

open Finset Real

def H1 : Prop :=
  ∀ x : ℕ, 4275 < x → x ≤ 8550 → ∃ q : ℕ, q.Prime ∧ x<q ∧
    (q:ℝ)≤(x:ℝ)*(1+1/(2*Real.log (x:ℝ)^2))

def H2 : Prop :=
  ∀ x : ℕ, 8550 < x → ∃ q : ℕ, q.Prime ∧ x<q ∧
    (q:ℝ)≤(x:ℝ)*(1+1/(2*Real.log (x:ℝ)^2))

theorem main : H1 → H2 → OMA.R_OeisA238568_conjecture_3_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 x hlo
  by_cases h : x ≤ 8550
  · exact h1 x hlo h
  · exact h2 x (Nat.lt_of_not_ge h)

end OMA.R_OeisA238568_conjecture_3_R1_H2_R1_H1_R1_H2_R1
