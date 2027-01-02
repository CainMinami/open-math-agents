import OMAReductions.R_SnakeInBox_snake_small_dimensions_R2_H2_R1

/-!
Refine H2 at k = 600.
-/

namespace OMA.R_SnakeInBox_snake_small_dimensions_R2_H2_R1_H2_R1

open SnakeInBox List

def H1 : Prop :=
  ∀ k : ℕ, 300 < k → k ≤ 600 → k < 9 →
    LongestSnakeInTheBox k ≤ ([0, 1, 2, 4, 7, 13, 26, 50, 98] : List ℕ).getD k 0

def H2 : Prop :=
  ∀ k : ℕ, 600 < k → k < 9 →
    LongestSnakeInTheBox k ≤ ([0, 1, 2, 4, 7, 13, 26, 50, 98] : List ℕ).getD k 0

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R2_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 600
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_SnakeInBox_snake_small_dimensions_R2_H2_R1_H2_R1
