import OMAStatements.S_mo_453704_c2
open OMA.S_mo_453704_c2 Filter Asymptotics Topology

private theorem matrixThird (u : ℝ → ℝ) (e x : ℝ) :
    (matrixIter u (fun _ => 0) e 3 3 x).c =
      deriv (deriv u) x + e^2 * u x ^ 3 / 4 := by
  simp [matrixIter, force, conv, Finset.sum_range_succ, shifted, invR]
  ring

private theorem scalarThird (u : ℝ → ℝ) (x : ℝ) :
    scalarIter u 3 3 x = deriv (deriv u) x + u x ^ 2 := by
  simp [scalarIter, conv, Finset.sum_range_succ]
  ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453704_c2.main) := by
  intro h
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  let u : SchwartzMap ℝ ℝ := b.hasCompactSupport.toSchwartzMap b.contDiff
  have hu : u 0 = 1 := b.one_of_mem_closedBall (by simp [b])
  obtain ⟨hl, hr⟩ := h u 0 3 0
  have hz : Tendsto (fun e : ℝ => e^2) (𝓝[>] 0) (𝓝 0) := by
    have hi : Tendsto (fun e : ℝ => e) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hi.pow 2
  have hd : Tendsto (fun e : ℝ => e^2 / 4 - 1) (𝓝[>] 0) (𝓝 0) := by
    refine ((hl.sub hr).trans_tendsto hz).congr (fun e => ?_)
    change ((matrixIter u (fun _ => 0) e 3 3 0).a +
      (matrixIter u (fun _ => 0) e 3 3 0).c)/2 - scalarIter u 3 3 0 -
      (((matrixIter u (fun _ => 0) e 3 3 0).a -
      (matrixIter u (fun _ => 0) e 3 3 0).c)/2 -
      scalarIter (fun _ => -(0 : ℝ)) 3 3 0) = e^2 / 4 - 1
    rw [matrixThird, scalarThird, scalarThird, hu]
    simp
    ring
  have hn : Tendsto (fun e : ℝ => e^2 / 4 - 1) (𝓝[>] 0) (𝓝 (-1)) := by
    simpa using (hz.div_const 4).sub_const 1
  have := tendsto_nhds_unique hd hn
  norm_num at this
