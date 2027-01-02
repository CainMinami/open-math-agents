import OMAReductions.R_oeis_a215962_R1_H1_R1
import Mathlib

open OMA.S_oeis_a215962

open Filter Asymptotics Real Set MeasureTheory
open scoped Topology

private lemma derivLi {x : ℝ} (hx : 2 ≤ x) : HasDerivAt Li (1 / log x) x := by
  have hcont : ∀ t : ℝ, 2 ≤ t → ContinuousAt (fun v : ℝ => 1 / log v) t := by
    intro t ht
    exact continuousAt_const.div (continuousAt_log (by linarith)) (log_pos (by linarith)).ne'
  have hi : ContinuousOn (fun v : ℝ => 1 / log v) (uIcc 2 x) := by
    rw [uIcc_of_le hx]
    exact fun t ht => (hcont t ht.1).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right hi.intervalIntegrable
    (show StronglyMeasurableAtFilter (fun t : ℝ => 1 / log t) (𝓝 x) volume from
      (measurable_const.div measurable_log).stronglyMeasurable.stronglyMeasurableAtFilter)
    (hcont x hx)

private lemma lowerLi (s k : ℝ) (hk : k < s) :
    ∀ᶠ x : ℝ in atTop, k * (x / log x) < s * Li x := by
  obtain ⟨m, hkm, hms⟩ := exists_between hk
  let F := fun x : ℝ => s * Li x - m * (x / log x)
  have hd : ∀ᶠ x : ℝ in atTop, DifferentiableAt ℝ F x ∧ 0 ≤ deriv F x := by
    filter_upwards [eventually_ge_atTop (2 : ℝ),
      (tendsto_log_atTop.const_div_atTop m).eventually (lt_mem_nhds (sub_neg.mpr hms))]
      with x hx h
    have hx0 : x ≠ 0 := by linarith
    have hlog := log_pos (show 1 < x by linarith)
    have hD : HasDerivAt F (s * (1 / log x) - m * ((1 * log x - x * x⁻¹) / log x ^ 2)) x :=
      ((derivLi hx).const_mul s).sub (((hasDerivAt_id' x).div
        (hasDerivAt_log hx0) hlog.ne').const_mul m)
    refine ⟨hD.differentiableAt, ?_⟩
    rw [hD.deriv, mul_inv_cancel₀ hx0]
    have he : s * (1 / log x) - m * ((1 * log x - 1) / log x ^ 2) =
        (s - m + m / log x) / log x := by field_simp; ring
    rw [he]
    exact div_nonneg (by linarith) hlog.le
  obtain ⟨a, ha⟩ := eventually_atTop.1 hd
  have hmon : MonotoneOn F (Ici a) := monotoneOn_of_deriv_nonneg (convex_Ici a)
    (fun x hx => (ha x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (ha x (interior_subset hx)).1.differentiableWithinAt)
    (fun x hx => (ha x (interior_subset hx)).2)
  have ht : Tendsto (fun x : ℝ => log x / x) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨isLittleO_log_id_atTop.tendsto_div_nhds_zero, ?_⟩
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact div_pos (log_pos hx) (by linarith)
  have hg : Tendsto (fun x : ℝ => x / log x) atTop atTop := by
    simpa only [Pi.inv_def, inv_div] using ht.inv_tendsto_nhdsGT_zero
  filter_upwards [eventually_ge_atTop a,
    (hg.const_mul_atTop (sub_pos.mpr hkm)).eventually (eventually_gt_atTop (-F a))]
    with x hx h
  have hm := hmon (mem_Ici.mpr le_rfl) (mem_Ici.mpr hx) hx
  change F a ≤ s * Li x - m * (x / log x) at hm
  change -F a < (m - k) * (x / log x) at h
  linarith

lemma li_equiv : IsEquivalent atTop Li (fun x : ℝ => x / log x) := by
  apply isEquivalent_of_tendsto_one
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro k hk
    filter_upwards [eventually_gt_atTop (1 : ℝ), lowerLi 1 k hk] with x hx h
    exact (lt_div_iff₀ (div_pos (by linarith) (log_pos hx))).mpr (by simpa using h)
  · intro k hk
    filter_upwards [eventually_gt_atTop (1 : ℝ), lowerLi (-1) (-k) (by linarith)] with x hx h
    apply (div_lt_iff₀ (div_pos (by linarith : 0 < x) (log_pos hx))).mpr
    linarith

theorem OMA.solution : OMA.R_oeis_a215962_R1_H1_R1.H3 := li_equiv
