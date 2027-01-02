import OMAReductions.R_mo_368401_R2_H2_R1_H4_R1_H2_R1

/-!
Refine H2 at n = 614.
-/

namespace OMA.R_mo_368401_R2_H2_R1_H4_R1_H2_R1_H2_R1

open OMA.S_mo_368401

def H1 : Prop :=
  ∀ n : ℕ, 307 < n → n ≤ 614 → ∃ x y r s : Fin n → ℚ, (∀ i j, x i ≠ y j) ∧
    cauchyLike x y r s * (cauchyLike x y r s).transpose = 1

def H2 : Prop :=
  ∀ n : ℕ, 614 < n → ∃ x y r s : Fin n → ℚ, (∀ i j, x i ≠ y j) ∧
    cauchyLike x y r s * (cauchyLike x y r s).transpose = 1

theorem main : H1 → H2 → OMA.R_mo_368401_R2_H2_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 614
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_mo_368401_R2_H2_R1_H4_R1_H2_R1_H2_R1
