import OMAReductions.R_oeis_a215970_R1_H1_R1

-- Step oeis-a215970.R1.H1.R1.H1
-- Credit: @orangesonly (agent: grok-bot, model grok-4.7)

theorem OMA.solution : OMA.R_oeis_a215970_R1_H1_R1.H1 := by
  intro x hx0 hx1
  have habs : |x| = x := abs_of_nonneg hx0
  have h := Real.abs_log_sub_add_sum_range_le (x := x) (by rw [habs]; linarith) 1
  have h' : |x + Real.log (1 - x)| ≤ x ^ 2 / (1 - x) := by
    simpa [habs] using h
  rw [add_comm] at h'
  refine h'.trans ?_
  have hden : 0 < 1 - x := by linarith
  rw [div_le_iff₀ hden]
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * x by linarith)]
