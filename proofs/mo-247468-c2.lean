import OMAStatements.S_mo_247468_c2
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal
open OMA.S_mo_247468_c2

namespace TestCovariance

variable {n : ℕ}

private theorem measurable_cov : Measurable (cov (n := n)) := by
  unfold cov
  fun_prop

/-- With the first n observations fixed, each level has at most two last coordinates. -/
private theorem level_null (n : ℕ) (a : ℝ) :
    batchLaw n {x | cov x = a} = 0 := by
  let _ : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  unfold batchLaw
  apply Measure.measure_prod_null_of_ae_null (measurableSet_eq_fun measurable_cov measurable_const)
  apply Eventually.of_forall
  intro x
  let b := a * ((n : ℝ) + 1) - ∑ i, (x i)^2
  apply measure_mono_null (t := {Real.sqrt b, -Real.sqrt b})
  · intro y hy
    change ((∑ i, (x i)^2) + y^2) / ((n : ℝ) + 1) = a at hy
    have he : y^2 = b := by
      unfold b
      linarith [(div_eq_iff (by positivity : (n : ℝ) + 1 ≠ 0)).mp hy]
    have hb : 0 ≤ b := he ▸ sq_nonneg y
    exact sq_eq_sq_iff_eq_or_eq_neg.mp (he.trans (Real.sq_sqrt hb).symm)
  · exact ((Set.finite_singleton (-Real.sqrt b)).insert (Real.sqrt b)).measure_zero (gaussianReal 0 1)

private theorem optimal_iff {x : Batch n} (hx : 0 < cov x)
    {μ : ℝ} (hμ : 0 < μ) (h1 : μ < 1) (w : ℝ) :
    Optimal μ x w ↔ w = fit μ x := by
  have hf : |fit μ x * cov x - 1| ≤ μ := by
    rw [fit, div_mul_cancel₀ _ hx.ne', show 1 - μ - 1 = -μ by ring,
      abs_neg, abs_of_pos hμ]
  have hp : 0 < fit μ x := div_pos (sub_pos.mpr h1) hx
  have lower (v : ℝ) (hv : |v * cov x - 1| ≤ μ) : fit μ x ≤ v :=
    (div_le_iff₀ hx).mpr (by linarith [(abs_le.mp hv).1])
  constructor
  · rintro ⟨hw, hm⟩
    exact le_antisymm ((le_abs_self w).trans ((hm _ hf).trans_eq (abs_of_pos hp))) (lower w hw)
  · rintro rfl
    exact ⟨hf, fun v hv => (abs_of_pos hp).le.trans ((lower v hv).trans (le_abs_self v))⟩

private theorem ratio_null (n : ℕ) :
    ((batchLaw n).prod (batchLaw n)) {z | cov z.2 / cov z.1 = 1} = 0 := by
  apply Measure.measure_prod_null_of_ae_null
    (measurableSet_eq_fun ((measurable_cov.comp measurable_snd).div
      (measurable_cov.comp measurable_fst)) measurable_const)
  apply Eventually.of_forall
  intro x
  apply measure_mono_null _ (level_null n (cov x))
  intro y hy
  change cov y / cov x = 1 at hy
  by_cases hx : cov x = 0
  · simp [hx] at hy
  · exact (div_eq_iff hx).mp hy |>.trans (one_mul _)

end TestCovariance

open TestCovariance

theorem OMA.solution : type_of% @OMA.S_mo_247468_c2.main := by
  intro n
  let _ : IsProbabilityMeasure (batchLaw n) := by unfold batchLaw; infer_instance
  constructor
  · have h : ∀ᵐ x ∂batchLaw n, cov x ≠ 0 := by
      rw [ae_iff]
      simpa only [not_not] using level_null n 0
    filter_upwards [h] with x hx
    have hp : 0 < cov x := lt_of_le_of_ne (by unfold cov; positivity) (Ne.symm hx)
    exact fun _ hμ h1 => optimal_iff hp hμ h1
  intro C hC
  let P := (batchLaw n).prod (batchLaw n)
  let u : Batch n × Batch n → ℝ := fun z => cov z.2 / cov z.1
  have hu : Measurable u :=
    (measurable_cov.comp measurable_snd).div (measurable_cov.comp measurable_fst)
  -- The test event is contained in a nested family even when the event itself
  -- need not be monotone in the tolerance.
  let s (r : ℝ) := {z | |u z - 1| ≤ r * (C + |u z|)}
  have ht : Tendsto (P ∘ s) (𝓝[>] (0 : ℝ)) (𝓝 (P (⋂ r > 0, s r))) := by
    apply tendsto_measure_biInter_gt
    · intro r _
      exact (measurableSet_le (hu.sub measurable_const).abs
        (measurable_const.mul (measurable_const.add hu.abs))).nullMeasurableSet
    · intro i j _ hij z hz
      exact le_trans hz (mul_le_mul_of_nonneg_right hij (by positivity))
    · exact ⟨1, one_pos, measure_ne_top _ _⟩
  have hz : P (⋂ r > 0, s r) = 0 := by
    apply measure_mono_null _ (ratio_null n)
    intro z hz
    change u z = 1
    by_contra h
    have ha : 0 < |u z - 1| := abs_pos.mpr (sub_ne_zero.mpr h)
    have hb : 0 < C + |u z| := by positivity
    let r := (|u z - 1| / 2) / (C + |u z|)
    have hr : 0 < r := div_pos (half_pos ha) hb
    have he : |u z - 1| ≤ r * (C + |u z|) := mem_iInter₂.mp hz r hr
    rw [show r * (C + |u z|) = |u z - 1| / 2 from div_mul_cancel₀ _ hb.ne'] at he
    exact (not_lt.mpr he) (half_lt_self ha)
  rw [hz] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [self_mem_nhdsWithin] with μ hμ
  change 0 < μ at hμ
  apply measure_mono
  intro z h
  change |fit μ z.1 * cov z.2 - 1| ≤ C * μ at h
  rw [fit, div_mul_eq_mul_div, mul_div_assoc] at h
  change |(1 - μ) * u z - 1| ≤ C * μ at h
  change |u z - 1| ≤ μ * (C + |u z|)
  calc
    _ = |((1 - μ) * u z - 1) + μ * u z| := by congr 1; ring
    _ ≤ |(1 - μ) * u z - 1| + |μ * u z| := abs_add_le _ _
    _ ≤ C * μ + |μ * u z| := add_le_add_left h _
    _ = _ := by rw [abs_mul, abs_of_pos hμ]; ring
