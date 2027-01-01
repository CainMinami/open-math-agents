import OMAReductions.R_oeis_a087788_R1_H1_R1_H1_R1_H2_R1_H1_R1

open Filter Topology

private theorem scale (d r : ℕ) (N : ℕ → ℕ) (hd : 0 < d)
    (upper : ∀ X, X < (d*(N X+1)+r)^3*d)
    (lower : ∀ X, 0 < N X → (d*N X+r)^3*d ≤ X) :
    Tendsto N atTop atTop ∧
    Tendsto (fun X : ℕ => (X:ℝ)/(N X:ℝ)^3) atTop (𝓝 ((d:ℝ)^3*d)) := by
  have grow : Tendsto N atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop ((d*(b+1)+r)^3*d)] with X hX
    by_contra! bad
    exact (upper X).not_ge ((show (d*(N X+1)+r)^3*d ≤ (d*(b+1)+r)^3*d by gcongr).trans hX)
  have nreal : Tendsto (fun X => (N X:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp grow
  have eps : Tendsto (fun X => ((d:ℝ)+r)/(N X:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop nreal
  have env : Tendsto (fun X => ((d:ℝ)+((d:ℝ)+r)/(N X:ℝ))^3*d)
      atTop (𝓝 ((d:ℝ)^3*d)) := by
    simpa using (((tendsto_const_nhds (x := (d:ℝ))).add eps).pow 3).mul
      (tendsto_const_nhds (x := (d:ℝ)))
  refine ⟨grow,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds env ?_ ?_⟩
  · filter_upwards [grow.eventually (eventually_gt_atTop 0)] with X hx
    have pos : 0 < (N X:ℝ) := by exact_mod_cast hx
    apply (le_div_iff₀ (by positivity)).mpr
    have le : (d*N X)^3*d ≤ X := le_trans (by gcongr; omega) (lower X hx)
    rw [show (d:ℝ)^3*d*(N X:ℝ)^3 = (d*(N X:ℝ))^3*d by ring]
    exact_mod_cast le
  · filter_upwards [grow.eventually (eventually_gt_atTop 0)] with X hx
    have pos : 0 < (N X:ℝ) := by exact_mod_cast hx
    apply (div_le_iff₀ (by positivity)).mpr
    have e : ((d:ℝ)+((d:ℝ)+r)/(N X:ℝ))^3*d*(N X:ℝ)^3 =
        ((d:ℝ)*((N X:ℝ)+1)+r)^3*d := by
      field_simp
      ring
    rw [e]
    exact_mod_cast (upper X).le

theorem OMA.solution : OMA.R_oeis_a087788_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro d r N hd upper lower F L hF
  obtain ⟨grow,ratio⟩ := scale d r N hd upper lower
  let C := (d:ℝ)^3*d
  have cp : 0 < C := by unfold C; positivity
  let R := fun X : ℕ => (X:ℝ)/(N X:ℝ)^3
  change Tendsto R atTop (𝓝 C) at ratio
  have nreal : Tendsto (fun X => (N X:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp grow
  have lg := (ratio.log cp.ne').div_atTop (Real.tendsto_log_atTop.comp nreal)
  have logs : Tendsto (fun X : ℕ => Real.log X / Real.log (N X)) atTop (𝓝 3) := by
    have lim := lg.add (tendsto_const_nhds (x := (3:ℝ)))
    rw [zero_add] at lim
    refine lim.congr' ?_
    filter_upwards [nreal.eventually (eventually_gt_atTop 1),eventually_gt_atTop 0] with X hx hy
    have nz : (N X:ℝ) ≠ 0 := by linarith
    have ln := (Real.log_pos hx).ne'
    change Real.log ((X:ℝ)/(N X:ℝ)^3) / Real.log (N X) + 3 = _
    rw [Real.log_div (by positivity) (by positivity),Real.log_pow]
    push_cast
    field_simp
    ring
  have root : Tendsto (fun X => R X ^ (1/3:ℝ)) atTop (𝓝 (C^(1/3:ℝ))) :=
    ratio.rpow_const (Or.inl cp.ne')
  refine ⟨L * (3^3 / C^(1/3:ℝ)),?_⟩
  have final := (hF.comp grow).mul ((logs.pow 3).div root (by positivity))
  refine final.congr' ?_
  filter_upwards [nreal.eventually (eventually_gt_atTop 1),eventually_gt_atTop 0] with X hx hy
  have hp : 0 < (N X:ℝ) := by linarith
  have ln := (Real.log_pos hx).ne'
  have e : R X ^ (1/3:ℝ) = (X:ℝ)^(1/3:ℝ) / (N X:ℝ) := by
    unfold R
    rw [Real.div_rpow (by positivity) (by positivity),← Real.rpow_natCast_mul hp.le]
    norm_num
  change F (N X) * (Real.log (N X) ^ 3 / (N X:ℝ)) *
    ((Real.log X / Real.log (N X))^3 / R X^(1/3:ℝ)) = _
  rw [e]
  field_simp

