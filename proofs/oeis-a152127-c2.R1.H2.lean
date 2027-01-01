import OMAReductions.R_oeis_a152127_c2_R1

-- Credit: @thatoneguy006 and @perturbedmuffin (note 3420190) for the reduction.
open Asymptotics Filter Topology Finset Real

theorem OMA.solution : OMA.R_oeis_a152127_c2_R1.H2 := by
  intro F c hc hf
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  let G (n : ℕ) := (n : ℝ)^2 / log n ^ 2
  let D (n : ℕ) := G (n+1) - G n
  let e (n : ℕ) := ((n : ℝ)+1) * (log (n+1 : ℝ) - log n) / log (n+1 : ℝ)
  have he : Tendsto e atTop (𝓝 0) := by
    have hl := tendsto_log_atTop.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) hn)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (tendsto_const_nhds (x := (2 : ℝ)) |>.div_atTop hl) ?_ ?_
    · filter_upwards [eventually_ge_atTop 2] with n h
      have a : 1 < (n : ℝ) := by exact_mod_cast h
      have b := log_le_log (by linarith : 0 < (n : ℝ)) (by linarith : (n : ℝ) ≤ n+1)
      exact div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr b)) (log_nonneg (by linarith))
    · filter_upwards [eventually_ge_atTop 2] with n h
      have a : 1 < (n : ℝ) := by exact_mod_cast h
      have b := log_le_sub_one_of_pos (by positivity : 0 < ((n : ℝ)+1) / n)
      rw [log_div (by positivity) (by positivity)] at b
      apply div_le_div_of_nonneg_right _ (log_nonneg (by linarith))
      refine (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (n : ℝ)+1)).trans ?_
      field_simp
      linarith
  -- After scaling, D is (1-e) times (2+(1-e)/n).
  have hd : Tendsto (fun n => D n * log n ^ 2 / n) atTop (𝓝 2) := by
    have h := tendsto_const_nhds (x := (1 : ℝ)) |>.sub he
    have t := h.mul ((tendsto_const_nhds (x := (2 : ℝ))).add (h.div_atTop hn))
    simp only [sub_zero, add_zero, one_mul] at t
    apply t.congr'
    filter_upwards [eventually_ge_atTop 2] with n h₂
    have a : 1 < (n : ℝ) := by exact_mod_cast h₂
    have b := log_pos a
    have d := log_pos (by linarith : 1 < (n : ℝ)+1)
    simp only [D, G, e, Nat.cast_succ]
    field_simp
    ring
  have hp : ∀ᶠ n in atTop, 0 < (F n : ℝ) := by
    filter_upwards [hf.eventually (lt_mem_nhds hc)] with n h
    by_contra! h'
    have hz := le_antisymm h' (Nat.cast_nonneg _)
    simp [hz] at h
  have hs : Tendsto (fun n => ∑ i ∈ range n, (F i : ℝ)) atTop atTop := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 hp
    apply tendsto_atTop_mono' _ _ (tendsto_atTop_add_const_right atTop (-(N : ℝ)) hn)
    filter_upwards [eventually_ge_atTop N] with n h
    induction n, h using Nat.le_induction with
    | base => simp; positivity
    | succ k hk ih =>
      have h1 : (1 : ℝ) ≤ F k := by
        exact_mod_cast (show 0 < F k by exact_mod_cast hN k hk)
      rw [sum_range_succ, Nat.cast_succ]
      linarith
  -- Sum the negligible remainder and telescope the main term.
  let R (n : ℕ) := D n - 2 / c * F n
  have hr : R =o[atTop] (fun n => (F n : ℝ)) := by
    apply isLittleO_of_tendsto' (hp.mono fun n h hz => (h.ne' hz).elim)
    have t := (hd.div hf hc.ne').sub (tendsto_const_nhds (x := 2 / c))
    rw [sub_self] at t
    apply t.congr'
    filter_upwards [hp, eventually_ge_atTop 2] with n p h
    have a : 1 < (n : ℝ) := by exact_mod_cast h
    have b := log_pos a
    dsimp [R]
    field_simp

  have hg : Tendsto (fun n => G n / ∑ i ∈ range n, (F i : ℝ)) atTop (𝓝 (2 / c)) := by
    have t := (hr.sum_range (fun n => Nat.cast_nonneg _) hs).tendsto_div_nhds_zero.add
      (tendsto_const_nhds (x := 2 / c))
    rw [zero_add] at t
    apply t.congr'
    filter_upwards [hs.eventually (eventually_gt_atTop 0)] with n p
    have g0 : G 0 = 0 := by simp [G]
    simp only [R, sum_sub_distrib, ← mul_sum]
    rw [show ∑ i ∈ range n, D i = G n - G 0 from sum_range_sub G n, g0, sub_zero]
    field_simp
    ring
  have t := (hg.mul hf).inv₀ (by positivity)
  rw [div_mul_cancel₀ _ hc.ne', ← one_div] at t
  apply t.congr'
  filter_upwards [hp, hs.eventually (eventually_gt_atTop 0), eventually_ge_atTop 2] with n p q h
  have a : 1 < (n : ℝ) := by exact_mod_cast h
  have b := log_pos a
  dsimp [G]
  field_simp

