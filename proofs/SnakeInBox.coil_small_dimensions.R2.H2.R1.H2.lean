import OMAReductions.R_SnakeInBox_coil_small_dimensions_R2_H2_R1

-- Step SnakeInBox.coil_small_dimensions.R2.H2.R1.H2: hypothesis H2 of reduction SnakeInBox.coil_small_dimensions.R2.H2.R1
-- Credit: @Stewasev
-- H2 := ∀ k : ℕ, 300 < k → k < 9 →     LongestCoilInTheBox k ≤ ([0, 0, 4, 6, 8, 14, 26, 48, 96] : List ℕ).getD k 0

theorem OMA.solution : OMA.R_SnakeInBox_coil_small_dimensions_R2_H2_R1.H2 := by
  intro k h1 h2
  omega

