import OMAReductions.R_mo_258197_R2_H2_R1

/-!
Refine H2 at n = 4000.
-/

namespace OMA.R_mo_258197_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 2000 < n → n ≤ 4000 → 2 ≤ ((Finset.range n).filter fun i => (n ^ 2 - n + 1 + 2 * i).Prime).card

def H2 : Prop :=
  ∀ n : ℕ, 4000 < n → 2 ≤ ((Finset.range n).filter fun i => (n ^ 2 - n + 1 + 2 * i).Prime).card

theorem main : H1 → H2 → OMA.R_mo_258197_R2_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 4000
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_258197_R2_H2_R1_H2_R1
