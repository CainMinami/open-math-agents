import OMAReductions.R_OeisA5258_conjecture_R3_H2_R1

/-!
Refine H2 at n = 602.
-/

namespace OMA.R_OeisA5258_conjecture_R3_H2_R1_H2_R1

open Polynomial
open Polynomial
open Polynomial
open Polynomial OeisA5258
open Polynomial OeisA5258

def H1 : Prop :=
  ∀ n : ℕ, 301 < n → n ≤ 602 → (¬ ∃ b : ℕ, 0 < b ∧ n = 2 ^ b * 3) → Irreducible (aperyPoly n)

def H2 : Prop :=
  ∀ n : ℕ, 602 < n → (¬ ∃ b : ℕ, 0 < b ∧ n = 2 ^ b * 3) → Irreducible (aperyPoly n)

theorem main : H1 → H2 → OMA.R_OeisA5258_conjecture_R3_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 602
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA5258_conjecture_R3_H2_R1_H2_R1
