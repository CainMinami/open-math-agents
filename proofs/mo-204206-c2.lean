import OMAStatements.S_mo_204206_c2

open MeasureTheory Metric Metric.Snowflaking OMA.S_mo_204206_c2
open scoped NNReal

private theorem transfer (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (a : ℝ) (ha : 0 < a) (hb : a ≤ 1) (d : ℝ) (hd : 0 ≤ d) (s : Set X) :
    Measure.hausdorffMeasure (d / a)
      ((toSnowflaking : X ≃ Snowflaking X a ha hb) '' s) =
    Measure.hausdorffMeasure d s := by
  let f : X ≃ Snowflaking X a ha hb := toSnowflaking
  have hf : HolderOnWith 1 (⟨a, ha.le⟩ : ℝ≥0) f s := by
    intro x _ y _
    rw [ENNReal.coe_one, one_mul]
    exact le_rfl
  have hg : HolderOnWith 1 (⟨a⁻¹, by positivity⟩ : ℝ≥0) f.symm (f '' s) := by
    intro x _ y _
    rw [ENNReal.coe_one, one_mul]
    exact (edist_ofSnowflaking_ofSnowflaking x y).le
  apply le_antisymm
  · have H := hf.hausdorffMeasure_image_le (show 0 < a from ha) (div_nonneg hd ha.le)
    change Measure.hausdorffMeasure (d / a) (f '' s) ≤
      (1 : ENNReal) ^ (d / a) * Measure.hausdorffMeasure (a * (d / a)) s at H
    rw [ENNReal.one_rpow, one_mul, show a * (d / a) = d by field_simp] at H
    exact H
  · have H := hg.hausdorffMeasure_image_le (show 0 < a⁻¹ by positivity) hd
    change Measure.hausdorffMeasure d (f.symm '' (f '' s)) ≤
      (1 : ENNReal) ^ d * Measure.hausdorffMeasure (a⁻¹ * d) (f '' s) at H
    rw [Equiv.symm_image_image, ENNReal.one_rpow, one_mul, mul_comm a⁻¹, ← div_eq_mul_inv] at H
    exact H

theorem OMA.solution : type_of% @OMA.S_mo_204206_c2.main := by
  refine ⟨?_, transfer⟩
  rw [show (3/2 : ℝ) = 1 / (2/3) by norm_num,
    transfer ℝ _ _ _ 1 zero_le_one, hausdorffMeasure_real, Real.volume_Icc]
  norm_num
