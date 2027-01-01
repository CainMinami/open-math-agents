import OMAReductions.R_OeisA232174_conjecture_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 14000.
-/

namespace OMA.R_OeisA232174_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Finset
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, 7000 < n → n ≤ 14000 → ((Ico 1 n).filter fun y => ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      (p ∣ n-y+n*y ∨ (¬p ∣ n*(n+1) ∧
        ∃ z : ZMod p, z^2 = -(n : ZMod p) ∧ (y : ZMod p)*(1+z) = n))).card < n-1

def H2 : Prop :=
  ∀ n : ℕ, 14000 < n → ((Ico 1 n).filter fun y => ∃ p : ℕ, p.Prime ∧ p ≤ n ∧
      (p ∣ n-y+n*y ∨ (¬p ∣ n*(n+1) ∧
        ∃ z : ZMod p, z^2 = -(n : ZMod p) ∧ (y : ZMod p)*(1+z) = n))).card < n-1

theorem main : H1 → H2 → OMA.R_OeisA232174_conjecture_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 14000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA232174_conjecture_R1_H2_R1_H1_R1_H2_R1_H2_R1
