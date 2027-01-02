import OMAReductions.R_oeis_a376992_R2
import Mathlib

open Filter Topology

theorem OMA.solution : OMA.R_oeis_a376992_R2.H2 := by
  classical
  intro P C hC h c hc
  let T := fun x : ℝ => ∑ p ∈ Finset.Icc 1 ⌊x⌋₊, if P p then Real.log p else 0
  change Tendsto (fun x : ℝ => T x / Real.sqrt x) atTop (𝓝 C) at h
  have cp : 0 < c := by linarith
  have hlt : C < C * Real.sqrt c := by
    simpa using mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (by norm_num) hc) hC
  have lim : Tendsto (fun x : ℝ => T (c*x) / Real.sqrt x) atTop (𝓝 (C * Real.sqrt c)) := by
    have hp : 0 < Real.sqrt c := Real.sqrt_pos.mpr cp
    apply ((h.comp (tendsto_id.const_mul_atTop cp)).mul_const (Real.sqrt c)).congr'
    filter_upwards with x
    change T (c*x) / Real.sqrt (c*x) * Real.sqrt c = _
    rw [Real.sqrt_mul cp.le]
    field_simp
  filter_upwards [h.eventually_lt lim hlt, eventually_gt_atTop (0:ℝ)] with x h1 hx
  have gt : T x < T (c*x) := (div_lt_div_iff_of_pos_right (Real.sqrt_pos.mpr hx)).mp h1
  by_contra! empty
  apply gt.ne
  apply Finset.sum_subset
  · exact Finset.Icc_subset_Icc le_rfl (Nat.floor_mono (le_mul_of_one_le_left hx.le hc.le))
  · intro p hp np
    obtain ⟨lo,hi⟩ := Finset.mem_Icc.mp hp
    have lt : x < p := lt_of_not_ge fun le => np (Finset.mem_Icc.mpr ⟨lo,Nat.le_floor le⟩)
    have le : (p : ℝ) ≤ c*x :=
      (Nat.cast_le.mpr hi).trans (Nat.floor_le (mul_pos cp hx).le)
    exact if_neg fun yes => (empty p yes lt).not_ge le
