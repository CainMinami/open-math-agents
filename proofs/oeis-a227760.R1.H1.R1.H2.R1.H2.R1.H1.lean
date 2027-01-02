import OMAReductions.R_oeis_a227760_R1_H1_R1_H2_R1_H2_R1

/-!
# Step H1: the range `302 < k ≤ 604`

In the range, `k = r * r` forces `18 ≤ r ≤ 24` and `k = 2 * r ^ 2` forces `13 ≤ r ≤ 17`.
For each of these twelve values the kernel computes `σ₁ k` and finds `σ₁ k ≠ 2k - 1`,
except `k = 2 * 16 ^ 2 = 512 = 2 ^ 9`.
-/

theorem OMA.solution : OMA.R_oeis_a227760_R1_H1_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_oeis_a227760_R1_H1_R1_H2_R1_H2_R1.H1
  intro k h1 h2 hs hk
  rcases hk with ⟨r, rfl⟩ | ⟨r, rfl⟩
  · have hr1 : r ≤ 24 := by nlinarith
    have hr2 : 17 < r := by nlinarith
    exfalso
    interval_cases r <;> (revert hs; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel)
  · have hr1 : r ≤ 17 := by nlinarith
    have hr2 : 12 < r := by nlinarith
    interval_cases r <;>
      first
      | (exfalso; revert hs; rw [ArithmeticFunction.sigma_one_apply]; decide +kernel)
      | (refine ⟨9, ?_⟩; norm_num)
