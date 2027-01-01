import OMAStatements.S_arxiv_2101_07405_c2
import Mathlib

namespace W2101_07405

/-- A function with zero derivative on `[0,1]` is constant there. -/
theorem const_of_deriv_zero (F : ℝ → ℝ) (hF : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F 0 x) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, F x = F 0 := by
  intro x hx
  rcases eq_or_lt_of_le hx.1 with h0 | hpos
  · rw [← h0]
  · have hc : ContinuousOn F (Set.Icc 0 x) := fun y hy =>
      (hF y ⟨hy.1, hy.2.trans hx.2⟩).continuousAt.continuousWithinAt
    obtain ⟨c, hc1, hc2⟩ := exists_hasDerivAt_eq_slope F (fun _ => (0 : ℝ)) hpos hc
      (fun y hy => hF y ⟨hy.1.le, hy.2.le.trans hx.2⟩)
    have hne : x - 0 ≠ 0 := by linarith
    have := hc2.symm
    rw [div_eq_zero_iff] at this
    rcases this with h | h
    · linarith
    · exact absurd h hne

end W2101_07405

open OMA.S_arxiv_2101_07405_c2 W2101_07405 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2101_07405_c2.main := by
  intro D vs M u u' v v' v'' hD hvs hpos hu hv hv' hflux hflux0 heq hv0 hv1 hM
  have hI0 : (0 : ℝ) ∈ I := ⟨le_rfl, zero_le_one⟩
  have hI1 : (1 : ℝ) ∈ I := ⟨zero_le_one, le_rfl⟩
  -- the flux vanishes on I
  have hF : ∀ x ∈ I, u' x = u x * v' x := by
    intro x hx
    have := const_of_deriv_zero _ hflux x hx
    linarith
  -- u * exp (-v) is constant
  have hG : ∀ x ∈ I, HasDerivAt (fun y => u y * Real.exp (-v y)) 0 x := by
    intro x hx
    have h1 : HasDerivAt (fun y => u y * Real.exp (-v y))
        (u' x * Real.exp (-v x) + u x * (Real.exp (-v x) * -v' x)) x :=
      (hu x hx).mul ((hv x hx).neg.exp)
    convert h1 using 1
    rw [hF x hx]; ring
  have hGc := const_of_deriv_zero _ hG
  have hform : ∀ x ∈ I, u x = u 0 * Real.exp (v x - vs) := by
    intro x hx
    have h : u x * Real.exp (-v x) = u 0 * Real.exp (-v 0) := hGc x hx
    rw [hv0] at h
    have e1 : Real.exp (v x - vs) = Real.exp (v x) * Real.exp (-vs) := by
      rw [sub_eq_add_neg, Real.exp_add]
    have e2 : Real.exp (-v x) * Real.exp (v x) = 1 := by
      rw [← Real.exp_add]; simp
    calc u x = u x * Real.exp (-v x) * Real.exp (v x) := by rw [mul_assoc, e2, mul_one]
      _ = u 0 * Real.exp (-vs) * Real.exp (v x) := by rw [h]
      _ = u 0 * Real.exp (v x - vs) := by rw [e1]; ring
  -- v is convex on I
  have hconv : ConvexOn ℝ I v := by
    refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc 0 1) ?_ ?_ ?_ ?_ (f' := v')
      (f'' := v'')
    · exact fun y hy => (hv y hy).continuousAt.continuousWithinAt
    · intro x hx
      exact (hv x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      exact (hv' x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      have hx' := interior_subset hx
      have h := heq x hx'
      have hp := hpos x hx'
      have : 0 ≤ D * v'' x := by rw [h]; exact mul_nonneg hp.1.le hp.2
      by_contra hneg
      push Not at hneg
      nlinarith
  have hle : ∀ x ∈ I, v x ≤ vs := by
    intro x hx
    have hseg : x ∈ segment ℝ (0 : ℝ) 1 := by rw [segment_eq_Icc zero_le_one]; exact hx
    have := hconv.le_on_segment hI0 hI1 hseg
    rw [hv0, hv1, max_self] at this
    exact this
  have hule : ∀ x ∈ I, u x ≤ u 0 := by
    intro x hx
    rw [hform x hx]
    have h1 : Real.exp (v x - vs) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hle x hx])
    have h2 := (hpos 0 hI0).1
    nlinarith
  refine ⟨fun x hx => ⟨hform x hx, hle x hx, hule x hx⟩, ?_, ?_⟩
  · rw [hform 1 hI1, hv1, sub_self, Real.exp_zero, mul_one]
  · have hcont : ContinuousOn u (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      exact fun y hy => (hu y hy).continuousAt.continuousWithinAt
    have hint := hcont.intervalIntegrable (μ := MeasureTheory.volume)
    have hmono := intervalIntegral.integral_mono_on zero_le_one hint
      (intervalIntegrable_const (c := u 0)) (fun x hx => hule x hx)
    rw [hM] at hmono
    simpa using hmono
