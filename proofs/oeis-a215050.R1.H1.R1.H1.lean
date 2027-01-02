import OMAReductions.R_oeis_a215050_R1_H1_R1
import Mathlib

/-! # Removing the logarithmic integral from the prime-counting limit -/

open Filter MeasureTheory Topology OMA.S_oeis_a215050

private theorem liDeriv {x : ℝ} (hx : 2 ≤ x) :
    HasDerivAt li (Real.log x)⁻¹ x := by
  have hcon (t : ℝ) (ht : 2 ≤ t) : ContinuousAt (fun u : ℝ => (Real.log u)⁻¹) t :=
    (Real.continuousAt_log (by linarith : t ≠ 0)).inv₀ (Real.log_pos (by linarith : 1 < t)).ne'
  have hi : IntervalIntegrable (fun t : ℝ => (Real.log t)⁻¹) volume 2 x := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le hx]
    exact fun t ht => (hcon t ht.1).continuousWithinAt
  exact intervalIntegral.integral_hasDerivAt_right hi
    Real.measurable_log.inv.aestronglyMeasurable.stronglyMeasurableAtFilter (hcon x hx)

private theorem eventualLinearBound (a b : ℝ) (hab : 0 < a+b) :
    ∃ K : ℝ, ∀ᶠ x : ℝ in atTop, K ≤ a * li x + b * (x / Real.log x) := by
  let F := fun x : ℝ => a * li x + b * (x / Real.log x)
  have hd : ∀ᶠ x : ℝ in atTop, DifferentiableAt ℝ F x ∧ 0 ≤ deriv F x := by
    filter_upwards [eventually_ge_atTop (2:ℝ),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (b/(a+b)))] with x hx hx'
    have hlog := Real.log_pos (show 1 < x by linarith)
    have hx0 : x ≠ 0 := by linarith
    have hder := ((liDeriv hx).const_mul a).add
      (((hasDerivAt_id' x).div (Real.hasDerivAt_log hx0) hlog.ne').const_mul b)
    refine ⟨hder.differentiableAt, ?_⟩
    have hf : HasDerivAt F (a * (Real.log x)⁻¹ + b * ((1 * Real.log x - x * x⁻¹) / Real.log x ^ 2)) x := hder
    rw [hf.deriv]
    have h : b ≤ Real.log x * (a+b) := (div_le_iff₀ hab).mp hx'
    have haux : x * x⁻¹ = 1 := mul_inv_cancel₀ hx0
    rw [haux]
    field_simp
    nlinarith
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.1 hd
  have hm : MonotoneOn F (Set.Ici x₀) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici x₀)
    · exact fun x hx => (hx₀ x hx).1.continuousAt.continuousWithinAt
    · exact fun x hx => (hx₀ x (interior_subset hx)).1.differentiableWithinAt
    · exact fun x hx => (hx₀ x (interior_subset hx)).2
  exact ⟨F x₀, eventually_atTop.2 ⟨x₀,fun x hx => hm Set.self_mem_Ici hx hx⟩⟩

private theorem eventualPositive (a b : ℝ) (hab : 0 < a+b) :
    ∀ᶠ x : ℝ in atTop, 0 < a * (li x * (Real.log x / x)) + b := by
  let δ := (a+b)/2
  have hδ : 0 < δ := by unfold δ; linarith
  obtain ⟨K,hK⟩ := eventualLinearBound a (b-δ) (by unfold δ; linarith)
  have hzero : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  have ht : Tendsto (fun x : ℝ => K * (Real.log x / x)) atTop (𝓝 0) := by
    simpa only [mul_zero] using hzero.const_mul K
  filter_upwards [hK, ht.eventually (Ioi_mem_nhds (by linarith : -δ < 0)),
    eventually_gt_atTop (1:ℝ)] with x hx hlo h1
  change -δ < K * (Real.log x / x) at hlo
  have hx0 : 0 < x := by linarith
  have hp := Real.log_pos h1
  have hu := mul_le_mul_of_nonneg_right hx (div_pos hp hx0).le
  have he : x / Real.log x * (Real.log x / x) = 1 := by field_simp
  rw [add_mul, mul_assoc (b-δ), he, mul_one, mul_assoc a] at hu
  linarith

private theorem liNormalized :
    Tendsto (fun x : ℝ => li x * (Real.log x / x)) atTop (𝓝 1) := by
  apply tendsto_order.2
  constructor
  · intro y hy
    filter_upwards [eventualPositive 1 (-y) (by linarith)] with x hx
    linarith
  · intro y hy
    filter_upwards [eventualPositive (-1) y (by linarith)] with x hx
    linarith

private theorem decadeNormalization :
    Tendsto (fun n : ℕ => li ((10:ℝ)^n) * ((n:ℝ) * Real.log 10 / (10:ℝ)^n))
      atTop (𝓝 1) := by
  have hpow : Tendsto (fun n : ℕ => (10:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  simpa only [Function.comp_def, Real.log_pow] using liNormalized.comp hpow


theorem OMA.solution : OMA.R_oeis_a215050_R1_H1_R1.H1 := decadeNormalization
