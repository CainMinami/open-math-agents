import OMAReductions.R_oeis_a230515_R1_H1_R1

/-!
Refine H2 at n = 632.
-/

namespace OMA.R_oeis_a230515_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 316 < n → n ≤ 632 → Even n →
    ∃ x y z : ℕ, x + y + z = n ∧
      OMA.S_oeis_a230515.IsTerm x ∧
      OMA.S_oeis_a230515.IsTerm y ∧
      OMA.S_oeis_a230515.IsTerm z

def H2 : Prop :=
  ∀ n : ℕ, 632 < n → Even n →
    ∃ x y z : ℕ, x + y + z = n ∧
      OMA.S_oeis_a230515.IsTerm x ∧
      OMA.S_oeis_a230515.IsTerm y ∧
      OMA.S_oeis_a230515.IsTerm z

theorem main : H1 → H2 → OMA.R_oeis_a230515_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 632
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a230515_R1_H1_R1_H2_R1
