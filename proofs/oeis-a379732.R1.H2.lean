import OMAReductions.R_oeis_a379732_R1
import Mathlib

open OMA.S_oeis_a379732 MeasureTheory Metric Filter Topology

namespace PackingBounds

noncomputable def V (r : ℝ) := volume.real (ball (0 : EuclideanSpace ℝ (Fin 3)) r)

lemma pos {r : ℝ} (hr : 0 < r) : 0 < V r :=
  ENNReal.toReal_pos (measure_ball_pos volume _ hr).ne' measure_ball_ne_top

lemma scale {r : ℝ} (hr : 0 ≤ r) :
    V r = r ^ Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) * V 1 := by
  unfold V Measure.real
  rw [Measure.addHaar_ball volume _ hr, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr _)]

lemma shift (c : ℝ) : Tendsto (fun r => V (r+c) / V r) atTop (𝓝 1) := by
  have h : Tendsto (fun r : ℝ => 1 + c/r) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_const_nhds (x := c)).div_atTop (tendsto_id : Tendsto (fun x : ℝ => x) atTop atTop))
  have hp := h.pow (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)))
  rw [one_pow] at hp
  apply hp.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ), eventually_gt_atTop (-c)] with r hr hc
  rw [scale (by linarith : 0 ≤ r+c), scale hr.le,
    mul_div_mul_right _ _ (pos zero_lt_one).ne', ← div_pow, add_div, div_self hr.ne']

end PackingBounds

open PackingBounds

theorem OMA.solution : OMA.R_oeis_a379732_R1.H2 := by
  intro P l u D hl _ _ h
  let M := fun r : ℝ => volume.real ((⋃₀ P) ∩ ball 0 r)
  let F := fun r : ℝ => M r / V r
  have hF : IsBoundedUnder (· ≤ ·) atTop F := by
    apply isBoundedUnder_of_eventually_le (a := 1)
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    exact (div_le_one (pos hr)).mpr (measureReal_mono Set.inter_subset_right measure_ball_ne_top)
  have hFn : IsCoboundedUnder (· ≤ ·) atTop F := by
    apply isCoboundedUnder_le_of_le atTop (x := 0)
    intro r
    exact div_nonneg measureReal_nonneg measureReal_nonneg
  change l ≤ limsup F atTop ∧ limsup F atTop ≤ u
  constructor
  · have hL : Tendsto (fun r => l * (V (r + -D) / V r)) atTop (𝓝 l) := by
      simpa using (tendsto_const_nhds (x := l)).mul (shift (-D))
    have hle : (fun r => l * (V (r + -D) / V r)) ≤ᶠ[atTop] F := by
      filter_upwards [eventually_gt_atTop D] with r hr
      have hh : l * V (r + -D) ≤ M (r + -D + D) := (h (r + -D) (by linarith)).1
      rw [show r + -D + D = r by ring] at hh
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right hh measureReal_nonneg
    have hn : IsCoboundedUnder (· ≤ ·) atTop (fun r => l * (V (r + -D) / V r)) :=
      isCoboundedUnder_le_of_le atTop (x := 0) (fun _ =>
        mul_nonneg hl (div_nonneg measureReal_nonneg measureReal_nonneg))
    exact hL.limsup_eq.ge.trans (limsup_le_limsup hle hn hF)
  · have hU : Tendsto (fun r => u * (V (r+D) / V r)) atTop (𝓝 u) := by
      simpa using (tendsto_const_nhds (x := u)).mul (shift D)
    have hle : F ≤ᶠ[atTop] (fun r => u * (V (r+D) / V r)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (h r hr).2 measureReal_nonneg
    exact (limsup_le_limsup hle hFn hU.isBoundedUnder_le).trans hU.limsup_eq.le
