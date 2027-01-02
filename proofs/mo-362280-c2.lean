import OMAStatements.S_mo_362280_c2
open MeasureTheory Matrix
open scoped Matrix.Norms.L2Operator Matrix

theorem OMA.solution : type_of% @OMA.S_mo_362280_c2.main := by
  intro m n hm hn
  let E := Matrix (Fin m) (Fin n) ℝ
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  intro μ hp hac hi
  simp only [l2_opNorm_conjTranspose_mul_self, ← sq]
  refine ⟨fun W => Matrix.posSemidef_conjTranspose_mul_self W, hi, ?_⟩
  intro δ hδ
  let a := ∫ W, ‖W‖ ^ 2 ∂μ
  let s (k : ℕ) := {W : E | 1 / ((k : ℝ) + 1) < |‖W‖ ^ 2 - a|}
  have mono : Monotone s := by
    intro i j hij W hw
    exact lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity : (0:ℝ) < i + 1)
      (by gcongr)) hw
  have full : μ (⋃ k, s k) = 1 := by
    apply (prob_compl_eq_zero_iff (MeasurableSet.iUnion fun k => isOpen_lt continuous_const (by fun_prop) |>.measurableSet)).mp
    apply hac
    refine measure_mono_null ?_ (Measure.addHaar_sphere _ (0 : E) (Real.sqrt a))
    intro W hw
    rw [Metric.mem_sphere, dist_zero_right]
    have he : ‖W‖ ^ 2 = a := by
      by_contra h
      obtain ⟨k, hk⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr h))
      exact hw (Set.mem_iUnion.mpr ⟨k, hk⟩)
    rw [← he, Real.sqrt_sq (norm_nonneg W)]
  rw [mono.measure_iUnion] at full
  have hlt : ENNReal.ofReal (1 - δ) < ⨆ k, μ (s k) := by
    rw [full, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith [hδ.1])
  obtain ⟨k, hk⟩ := lt_iSup_iff.mp hlt
  refine ⟨1 / ((k : ℝ) + 1), by positivity, ?_⟩
  have ht := ENNReal.toReal_strict_mono (measure_ne_top μ (s k)) hk
  rw [ENNReal.toReal_ofReal (by linarith [hδ.2] : 0 ≤ 1 - δ)] at ht
  exact ht
