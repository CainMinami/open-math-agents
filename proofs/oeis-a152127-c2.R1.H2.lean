import OMAReductions.R_oeis_a152127_c2_R1

-- Credit: @thatoneguy006 and @perturbedmuffin (note 3420190) for the reduction.
open Asymptotics Filter Finset Real in
theorem OMA.solution : OMA.R_oeis_a152127_c2_R1.H2 := by
  intro F c hc hf
  have hn := tendsto_natCast_atTop_atTop (R := ℝ)
  have hm := hn.comp (tendsto_add_atTop_nat 1)
  let G (n : ℕ) := (n / log n : ℝ) ^ 2
  have hp : ∀ᶠ n in atTop, (F n : ℝ) ≠ 0 := (hf.eventually_ne hc.ne').mono fun n h z => h (by simp [z])
  have hs : Tendsto (fun n => ∑ i ∈ range n, (F i : ℝ)) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg fun _ => Nat.cast_nonneg _).1 fun h =>
      (h.tendsto_atTop_zero.eventually_lt_const one_pos |>.and hp).exists.elim fun _ _ => by simp_all
  have hr : (fun n => G (n+1) - G n - 2 / c * F n) =o[atTop] (F · : ℕ → ℝ) := by
    apply isLittleO_of_tendsto' (hp.mono fun n h z => absurd z h)
    have h := (((tendsto_mul_log_one_add_div_atTop (-1)).comp hm).div_atTop
      (tendsto_log_atTop.comp hm)).const_add 1
    have t := tendsto_sub_nhds_zero_iff.2 ((h.mul ((h.div_atTop hn).const_add 2)).div hf hc.ne')
    apply t.congr'
    filter_upwards [hp, hn.eventually_gt_atTop 1] with n p a
    have b := log_pos a
    have d := log_pos (a.trans (lt_add_one _))
    dsimp [G]
    push_cast
    rw [show 1 + -1 / ((n:ℝ)+1) = n / (n+1) by field, log_div]
    field
    all_goals positivity
  have t := (((hr.sum_range (fun _ => Nat.cast_nonneg _) hs).tendsto_div_nhds_zero.add_const (2 / c)).mul
    hf).inv₀ (by positivity)
  convert t.congr' ?_ using 2
  field
  filter_upwards [hp, hs.eventually_ne_atTop 0, hn.eventually_gt_atTop 1] with n p q a
  have b := log_pos a
  rw [sum_sub_distrib, sum_range_sub, ← mul_sum]
  field [G]
