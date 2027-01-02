import OMAStatements.S_oeis_a396354_c2

open OMA.S_oeis_a396354_c2

/- 内核遍历所有可能的支持集大小，包括大于 7 的情形。 -/
set_option maxHeartbeats 30000000 in
set_option maxRecDepth 4096 in
private theorem counts :
    onSupport 0 = 0 ∧ onSupport 1 = 10 ∧ onSupport 2 = 811 ∧
    onSupport 3 = 7178 ∧ onSupport 4 = 16400 ∧ onSupport 5 = 22000 ∧
    onSupport 6 = 15360 ∧ onSupport 7 = 4480 ∧ onSupport 8 = 0 ∧
    onSupport 9 = 0 ∧ onSupport 10 = 0 ∧ onSupport 11 = 0 ∧ onSupport 12 = 0 := by
  decide +kernel

private theorem chooseStep (n k : ℕ) :
    (n.choose (k+1) : ℚ) = (n.choose k : ℚ) * (n - (k : ℚ)) / (k+1 : ℚ) := by
  by_cases h : k ≤ n
  · apply (eq_div_iff (by positivity)).2
    have e := congrArg (Nat.cast : ℕ → ℚ) (Nat.choose_succ_right_eq n k)
    simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_sub h] using e
  · rw [Nat.choose_eq_zero_of_lt (show n < k + 1 by omega),
        Nat.choose_eq_zero_of_lt (show n < k by omega)]
    simp

set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a396354_c2.main := by
  intro n _
  have h : (n : ℤ) * (16 * n ^ 6 + 48 * n ^ 5 + 340 * n ^ 4 + 180 * n ^ 3 +
      2818 * n ^ 2 - 10011 * n + 6789) = (a n : ℤ) * 18 := by
    apply Int.cast_injective (α := ℚ)
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩ := counts
    simp only [a, Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12]
    rw [chooseStep n 6, chooseStep n 5, chooseStep n 4, chooseStep n 3,
      chooseStep n 2, chooseStep n 1, Nat.choose_one_right]
    ring
  rw [h, Int.mul_ediv_cancel _ (by decide : (18 : ℤ) ≠ 0)]
