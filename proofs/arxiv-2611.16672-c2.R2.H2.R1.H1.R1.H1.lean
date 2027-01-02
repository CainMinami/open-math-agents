import OMAReductions.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1
import Mathlib

-- Credit: @Qwert-ly

/-!
# The unit radial profile

The difference from the identity vanishes quadratically at one.
This gives the derivative at the join from a single two-sided slope limit.
-/

open Set Filter
open scoped Topology

namespace OMA.UnitRadial

private noncomputable def φ (u : ℝ) : ℝ :=
  if 0 < u ∧ u < 1 then u * Real.exp (-(Real.exp (-1 / (1 - u)) / u)) else max u 0

private lemma exp_bound {t : ℝ} (ht : 0 < t) :
    Real.exp (-1 / t) ≤ 4 * t ^ 2 := by
  let s := 1 / t / 2
  have h : Real.exp (-s) ≤ 2 * t := by
    rw [Real.exp_neg, ← one_div, div_le_iff₀ (Real.exp_pos s)]
    calc
      (1 : ℝ) = 1 / t * t := (div_mul_cancel₀ _ ht.ne').symm
      _ = 2 * t * s := by unfold s; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp s)) (by positivity)
  have e : -1 / t = -s + -s := by unfold s; ring
  rw [e, Real.exp_add]
  calc
    _ ≤ (2 * t) * (2 * t) := mul_le_mul h h (Real.exp_pos _).le (by positivity)
    _ = _ := by ring

private lemma bounds {v : ℝ} (hv : 0 ≤ v) :
    0 ≤ φ v ∧ φ v ≤ v ∧ v - φ v ≤ 4 * (1 - v) ^ 2 := by
  unfold φ
  split
  · rename_i h
    let a := Real.exp (-1 / (1 - v))
    have he : Real.exp (-(a / v)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (Real.exp_pos _).le hv))
    refine ⟨mul_nonneg hv (Real.exp_pos _).le, mul_le_of_le_one_right hv he, ?_⟩
    calc
      v - v * Real.exp (-(a / v)) = v * (1 - Real.exp (-(a / v))) := by ring
      _ ≤ v * (a / v) := by
        apply mul_le_mul_of_nonneg_left _ hv
        linarith only [Real.add_one_le_exp (-(a / v))]
      _ = a := by rw [mul_comm, div_mul_cancel₀ _ h.1.ne']
      _ ≤ _ := exp_bound (sub_pos.mpr h.2)
  · rw [max_eq_left hv, sub_self]
    exact ⟨hv, le_rfl, by positivity⟩

private lemma deriv_one : HasDerivAt φ 1 1 := by
  have h₁ : φ 1 = 1 := by
    have h : ¬ ((0 : ℝ) < 1 ∧ (1 : ℝ) < 1) := fun p => (lt_irrefl _) p.2
    rw [φ, if_neg h, max_eq_left zero_le_one]
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one)),
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (1 : ℝ) (show 0 < ε / 4 by positivity))]
    with v hv hv₀ hvε
  have hn : v - 1 ≠ 0 := sub_ne_zero.mpr (show v ≠ 1 from hv)
  have hs : |v - 1| < ε / 4 := by rw [← Real.dist_eq]; exact hvε
  have hb := bounds (show 0 < v from hv₀).le
  have eq : (φ v - 1) / (v - 1) - 1 = (φ v - v) / (v - 1) := by
    calc
      _ = (φ v - 1) / (v - 1) - (v - 1) / (v - 1) := by rw [div_self hn]
      _ = _ := by rw [← sub_div, sub_sub_sub_cancel_right]
  rw [Real.dist_eq, slope_def_field, h₁, eq, abs_div, abs_sub_comm (φ v),
    abs_of_nonneg (sub_nonneg.mpr hb.2.1), div_lt_iff₀ (abs_pos.mpr hn)]
  calc
    v - φ v ≤ 4 * (1 - v) ^ 2 := hb.2.2
    _ = 4 * |v - 1| * |v - 1| := by rw [mul_assoc, ← sq, sq_abs]; ring
    _ < _ := mul_lt_mul_of_pos_right (by linarith only [hs]) (abs_pos.mpr hn)

private lemma positive_deriv (u : ℝ) (hu : 0 < u) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt φ d u := by
  have hi : HasDerivAt (fun v : ℝ => v) 1 u := hasDerivAt_id u
  rcases lt_trichotomy u 1 with h | rfl | h
  · have ht := sub_pos.mpr h
    have hq : HasDerivAt (fun v : ℝ => -1 / (1 - v)) (-1 / (1 - u) ^ 2) u := by
      simpa using (hasDerivAt_const u (-1 : ℝ)).fun_div
        ((hasDerivAt_const u (1 : ℝ)).fun_sub hi) ht.ne'
    have hd := hi.fun_mul (hq.exp.fun_div hi hu.ne').fun_neg.exp
    refine ⟨_, ?_, hd.congr_of_eventuallyEq ?_⟩
    · refine add_pos (mul_pos zero_lt_one (Real.exp_pos _))
        (mul_pos hu (mul_pos (Real.exp_pos _) (neg_pos.mpr ?_)))
      refine div_neg_of_neg_of_pos (sub_neg.mpr ?_) (pow_pos hu 2)
      refine lt_trans (mul_neg_of_neg_of_pos ?_ hu) (mul_pos (Real.exp_pos _) zero_lt_one)
      exact mul_neg_of_pos_of_neg (Real.exp_pos _)
        (div_neg_of_neg_of_pos (neg_lt_zero.mpr zero_lt_one) (pow_pos ht 2))
    · filter_upwards [Ioo_mem_nhds hu h] with v hv
      rw [φ, if_pos (show 0 < v ∧ v < 1 from hv)]
  · exact ⟨1, zero_lt_one, deriv_one⟩
  · refine ⟨1, zero_lt_one, hi.congr_of_eventuallyEq ?_⟩
    filter_upwards [Ioi_mem_nhds h] with v hv
    have hv₁ : 1 < v := hv
    have hout : ¬ (0 < v ∧ v < 1) := fun p => (not_lt_of_ge hv₁.le) p.2
    rw [φ, if_neg hout, max_eq_left (zero_le_one.trans hv₁.le)]

private lemma continuous_ray : ContinuousOn φ (Ici 0) := by
  intro u hu
  rcases (show 0 ≤ u from hu).eq_or_lt with e | h
  · subst u
    change Tendsto φ (𝓝[Ici (0 : ℝ)] 0) (𝓝 (φ 0))
    have h₀ : φ 0 = 0 := by simp [φ]
    rw [h₀, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hε)]
      with v hv hvε
    have hb := bounds (show 0 ≤ v from hv)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hb.1]
    exact hb.2.1.trans_lt hvε
  · obtain ⟨_, _, hd⟩ := positive_deriv u h
    exact hd.continuousAt.continuousWithinAt

end OMA.UnitRadial

open OMA.UnitRadial

theorem OMA.solution : OMA.R_arxiv_2611_16672_c2_R2_H2_R1_H1_R1.H1 := by
  refine ⟨continuous_ray.mono (fun _ hx => hx.1),
    strictMonoOn_of_deriv_pos (convex_Ici 0) continuous_ray ?_, positive_deriv⟩
  intro u hu
  rw [interior_Ici] at hu
  obtain ⟨_, hd, h⟩ := positive_deriv u hu
  change 0 < deriv φ u
  rw [h.deriv]
  exact hd
