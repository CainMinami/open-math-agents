import OMAStatements.S_mo_185665_c2

open Filter
open scoped Topology

namespace Schwarzschild
noncomputable section

def radius (c u : ℝ) := u - c / (6 * u ^ 2)
def radiusSlope (c u : ℝ) := 1 + c / (3 * u ^ 3)
def value (c u : ℝ) := u ^ 2 + c / (3 * u)

lemma radius_deriv (c u : ℝ) (hu : 0 < u) :
    HasDerivAt (radius c) (radiusSlope c u) u := by
  unfold radius radiusSlope
  convert (hasDerivAt_id' u).sub ((hasDerivAt_const u c).div ((hasDerivAt_id' u).pow 2 |>.const_mul 6)
    (by simp only [Pi.pow_apply]; positivity)) using 1 <;> try rfl
  norm_num [Pi.pow_apply]
  field_simp; ring

lemma radiusSlope_deriv (c u : ℝ) (hu : 0 < u) :
    HasDerivAt (radiusSlope c) (-c / u ^ 4) u := by
  unfold radiusSlope
  convert (((hasDerivAt_const u c).div ((hasDerivAt_id' u).pow 3 |>.const_mul 3)
    (by simp only [Pi.pow_apply]; positivity)).const_add 1) using 1 <;> try rfl
  norm_num [Pi.pow_apply]
  field_simp

lemma value_deriv (c u : ℝ) (hu : 0 < u) :
    HasDerivAt (value c) (2 * radius c u) u := by
  unfold value radius
  convert ((hasDerivAt_id' u).pow 2).add ((hasDerivAt_const u c).div ((hasDerivAt_id' u).const_mul 3)
    (by positivity)) using 1 <;> try rfl
  norm_num [Pi.pow_apply]
  field_simp; ring

/-- Invert the radius in reciprocal coordinates near zero. -/
lemma branch (c : ℝ) : ∃ t : ℝ → ℝ, Tendsto t atTop atTop ∧
    ∀ᶠ r in atTop, ContinuousAt t r ∧ radius c (t r) = r := by
  let f : ℝ → ℝ := fun x => x / (1 - c / 6 * x ^ 3)
  have h0 : f 0 = 0 := by simp [f]
  have hf : HasStrictDerivAt f 1 0 := by
    have hd : ContDiffAt ℝ 1 f 0 := by unfold f; fun_prop (disch := norm_num)
    refine hd.hasStrictDerivAt' ?_ (by norm_num)
    unfold f
    convert (hasDerivAt_id' (0 : ℝ)).div
      ((((hasDerivAt_id' (0 : ℝ)).pow 3).const_mul (c/6)).const_sub 1)
      (by norm_num) using 1 <;> try rfl
    norm_num [Pi.pow_apply]
  let g := hf.localInverse f 1 0 one_ne_zero
  have H := hf.hasStrictFDerivAt_equiv one_ne_zero
  have hg : Tendsto g (𝓝 0) (𝓝 0) := by
    simpa only [h0] using H.localInverse_tendsto
  have hc : ∀ᶠ y in 𝓝 0, ContinuousAt g y := by
    rw [← h0]
    filter_upwards [(H.toOpenPartialHomeomorph f).open_target.mem_nhds
      H.image_mem_toOpenPartialHomeomorph_target] with y hy
    exact (H.toOpenPartialHomeomorph f).continuousAt_symm hy
  have he : ∀ᶠ y in 𝓝 0, f (g y) = y := by
    simpa only [h0] using hf.eventually_right_inverse one_ne_zero
  let x : ℝ → ℝ := fun r => g r⁻¹
  have hi : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hx : Tendsto x atTop (𝓝 0) := hg.comp hi
  have hp : ∀ᶠ r in atTop, 0 < x r := by
    have hl : Tendsto (fun r => 1 - c / 6 * x r ^ 3) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        (tendsto_const_nhds.mul (hx.pow 3) (a := c / 6))
    filter_upwards [hl.eventually (lt_mem_nhds zero_lt_one), hi.eventually he,
      eventually_gt_atTop (0 : ℝ)] with r hd hr h
    change x r / (1 - c / 6 * x r ^ 3) = r⁻¹ at hr
    rw [div_eq_iff (ne_of_gt hd)] at hr
    exact hr.symm ▸ (show 0 < r⁻¹ * (1 - c / 6 * x r ^ 3) from mul_pos (inv_pos.mpr h) hd)
  refine ⟨fun r => (x r)⁻¹, tendsto_inv_nhdsGT_zero.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hx, hp⟩), ?_⟩
  filter_upwards [hp, hi.eventually hc, hi.eventually he, eventually_gt_atTop (0 : ℝ)]
    with r hr hc' he' h
  refine ⟨(hc'.comp (continuousAt_id.inv₀ h.ne')).inv₀ hr.ne', ?_⟩
  calc
    _ = (f (x r))⁻¹ := by unfold radius f; rw [inv_div]; field_simp
    _ = r := by rw [show f (x r) = r⁻¹ from he', inv_inv]

end
end Schwarzschild

open Schwarzschild

theorem OMA.solution : type_of% @OMA.S_mo_185665_c2.main := by
  intro c
  obtain ⟨t, ht, hb⟩ := branch c
  let W := fun r => value c (t r)
  have hi : Tendsto (fun r => (t r)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp ht
  have hs : Tendsto (fun r => radiusSlope c (t r)) atTop (𝓝 1) := by
    have h : Tendsto (fun r => 1 + c / 3 * (t r)⁻¹ ^ 3) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := c / 3)).mul (hi.pow 3))
    apply h.congr'
    filter_upwards [ht.eventually (eventually_gt_atTop 0)] with r hu
    unfold radiusSlope
    field_simp
  obtain ⟨b, h⟩ := eventually_atTop.1 (hb.and ((ht.eventually
    (eventually_gt_atTop 0)).and (hs.eventually (lt_mem_nhds zero_lt_one))))
  let R := max 1 b
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have data (r : ℝ) (hr : R < r) := h r ((le_max_right 1 b).trans hr.le)
  have fact (r : ℝ) (hr : R < r) : W r = t r ^ 2 * radiusSlope c (t r) := by
    have hu := (data r hr).2.1
    unfold W value radiusSlope
    field_simp
  have first (r : ℝ) (hr : R < r) :
      HasDerivAt t (radiusSlope c (t r))⁻¹ r ∧
      HasDerivAt W (2 * r / radiusSlope c (t r)) r := by
    obtain ⟨⟨hc, he⟩, hu, hd⟩ := data r hr
    have dt := HasDerivAt.of_local_left_inverse hc (radius_deriv c _ hu) hd.ne'
      (by filter_upwards [lt_mem_nhds hr] with y hy using (data y hy).1.2)
    refine ⟨dt, ?_⟩
    have dw := (value_deriv c _ hu).comp r dt
    rw [he] at dw
    rw [div_eq_mul_inv]
    exact dw
  refine ⟨R, W, t, hR, ?_, ?_⟩
  · intro r hr
    obtain ⟨⟨_, he⟩, hu, hd⟩ := data r hr
    obtain ⟨dt, dw⟩ := first r hr
    have hr0 := hR.trans hr
    have hw : 0 < W r := by rw [fact r hr]; positivity
    have eq : deriv W =ᶠ[𝓝 r] fun y => 2 * y / radiusSlope c (t y) := by
      filter_upwards [lt_mem_nhds hr] with y hy using (first y hy).2.deriv
    have d2 := (((hasDerivAt_id' r).const_mul 2).div
      ((radiusSlope_deriv c _ hu).comp r dt) hd.ne').congr_of_eventuallyEq eq
    refine ⟨hu, he.symm, rfl, hw, dw.differentiableAt, d2.differentiableAt, ?_⟩
    rw [d2.deriv, dw.deriv, fact r hr]
    simp only [Function.comp_apply]
    field_simp
    ring
  · have hl : Tendsto (fun r => 1 - c / 6 * (t r)⁻¹ ^ 3) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := c / 6)).mul (hi.pow 3))
    have hq : Tendsto (fun r => r / t r) atTop (𝓝 1) := by
      apply hl.congr'
      filter_upwards [eventually_gt_atTop R] with r hr
      obtain ⟨⟨_, he⟩, hu, _⟩ := data r hr
      rw [eq_div_iff hu.ne', ← sub_eq_zero]
      unfold radius at he
      field_simp at he ⊢
      linarith
    have lim := hs.div (hq.pow 2) (by norm_num)
    rw [one_pow, div_one] at lim
    apply lim.congr'
    filter_upwards [eventually_gt_atTop R] with r hr
    rw [Pi.div_apply, fact r hr, div_pow, div_div_eq_mul_div]
    ring
