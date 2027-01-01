import OMAReductions.R_oeis_a002049_R1_H1_R1
import Mathlib

/-! Inverting the exact ranks from @thatoneguy006's formulation.
Injectivity suffices to escape every finite interval. Taking logarithms
of the rank estimate recovers the first logarithmic scale, and taking
logarithms once more recovers the second one. -/

open Filter Real Asymptotics

theorem OMA.solution : OMA.R_oeis_a002049_R1_H1_R1.H2 := by
  intro s C inj rank asymp
  have hs : Tendsto s atTop atTop := by simpa [Nat.cofinite_eq_atTop] using inj.tendsto_cofinite
  let x := fun n => (s n : ℝ)
  have hn : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hx : Tendsto x atTop atTop := hn.comp hs
  have hl : Tendsto (fun n => log (x n)) atTop atTop := tendsto_log_atTop.comp hx
  have hll : Tendsto (fun n => log (log (x n))) atTop atTop := tendsto_log_atTop.comp hl
  have h : Tendsto (fun n : ℕ => n * log (x n) / (x n * log (log (x n)))) atTop (nhds 1) := by
    have corr : Tendsto (fun n : ℕ => 1 - 1 / ((n:ℝ)+1)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
    rw [← one_mul (1:ℝ)]
    refine (corr.mul (asymp.comp hs)).congr' ?_
    filter_upwards [hx.eventually (eventually_gt_atTop 0),
      hll.eventually (eventually_gt_atTop 0)] with n hp hq
    simp only [Function.comp_apply, rank, Nat.cast_add, Nat.cast_one, ← show x n = (s n : ℝ) from rfl]
    field_simp
    ring
  have pl := hl.eventually (eventually_gt_atTop 0)
  have pll := hll.eventually (eventually_gt_atTop 0)
  have ratio : Tendsto (fun n : ℕ => log n / log (x n)) atTop (nhds 1) := by
    have h₁ := (h.log one_ne_zero).div_atTop hl
    have h₂ := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
    have h₃ := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hll).mul h₂
    have lim := (((h₁.sub h₂).add h₃).add (tendsto_const_nhds (x := (1:ℝ))))
    rw [zero_sub, neg_zero, zero_mul, zero_add, zero_add] at lim
    refine lim.congr' ?_
    filter_upwards [hn.eventually (eventually_gt_atTop 0), hx.eventually (eventually_gt_atTop 0),
      pl, pll] with n hn' hx' hp hq
    simp only [Function.comp_apply, id_eq]
    rw [log_div (by positivity) (by positivity), log_mul hn'.ne' hp.ne', log_mul hx'.ne' hq.ne']
    field_simp
    ring
  have equiv : (fun n : ℕ => log n) ~[atTop] (fun n => log (x n)) :=
    (isEquivalent_iff_tendsto_one (pl.mono fun _ h => h.ne')).mpr ratio
  have ratio₂ := (isEquivalent_iff_tendsto_one (pll.mono fun _ h => h.ne')).mp (equiv.log hl)
  have lim := (ratio₂.div ratio one_ne_zero).div h one_ne_zero
  rw [div_one, div_one] at lim
  refine lim.congr' ?_
  filter_upwards [hn.eventually (eventually_gt_atTop 1), hx.eventually (eventually_gt_atTop 0),
    pl, pll] with n hn' hx' hp hq
  have := Real.log_pos hn'
  change (log (log n) / log (log (x n))) / (log n / log (x n)) /
    (n * log (x n) / (x n * log (log (x n)))) = x n * log (log n) / (n * log n)
  field_simp

