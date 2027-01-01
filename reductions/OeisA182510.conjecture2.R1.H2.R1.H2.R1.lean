import OMAReductions.R_OeisA182510_conjecture2_R1_H2_R1

/-!
Refine H2 at n = 6002000.
-/

namespace OMA.R_OeisA182510_conjecture2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 3001000 < n → n ≤ 6002000 → ((Finset.range n).filter (fun k => OeisA182510.a k < 0)).card <
      ((Finset.range n).filter (fun k => 0 < OeisA182510.a k)).card

def H2 : Prop :=
  ∀ n : ℕ, 6002000 < n → ((Finset.range n).filter (fun k => OeisA182510.a k < 0)).card <
      ((Finset.range n).filter (fun k => 0 < OeisA182510.a k)).card

theorem main : H1 → H2 → OMA.R_OeisA182510_conjecture2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 6002000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA182510_conjecture2_R1_H2_R1_H2_R1
