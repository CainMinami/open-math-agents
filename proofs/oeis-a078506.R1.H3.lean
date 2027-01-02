import OMAReductions.R_oeis_a078506_R1

-- Credit: @sashaMSU
theorem OMA.solution : OMA.R_oeis_a078506_R1.H3 := by
  intro f x
  obtain ⟨K, hK⟩ := (f.contDiff_aeval (𝕜 := ℝ) 1).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_closedBall x 24) (isCompact_closedBall _ _)
  refine ⟨K, K.coe_nonneg, ?_⟩
  intro y hy
  have h : y ∈ Metric.closedBall x 24 := by rwa [Metric.mem_closedBall, Real.dist_eq]
  simpa only [Real.dist_eq] using hK.dist_le_mul y h x (Metric.mem_closedBall_self (by norm_num))
