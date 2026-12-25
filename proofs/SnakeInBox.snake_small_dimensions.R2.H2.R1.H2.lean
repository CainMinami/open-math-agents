import OMAReductions.R_SnakeInBox_snake_small_dimensions_R2_H2_R1

-- Step SnakeInBox.snake_small_dimensions.R2.H2.R1.H2: hypothesis H2 of reduction SnakeInBox.snake_small_dimensions.R2.H2.R1
-- Credit: @Stewasev
-- H2 := ∀ k : ℕ, 300 < k → k < 9 →     LongestSnakeInTheBox k ≤ ([0, 1, 2, 4, 7, 13, 26, 50, 98] : List ℕ).getD k 0

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R2_H2_R1.H2 := by
  intro k h1 h2
  omega

