import OMAStatements.S_mo_247468_c2
import Mathlib

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace OMA_Helpers
open OMA.S_mo_247468_c2

lemma measurable_cov (n : ℕ) : Measurable (cov : Batch n → ℝ) := by
  unfold cov
  fun_prop

instance (n : ℕ) : IsProbabilityMeasure (batchLaw n) := by
  unfold batchLaw
  infer_instance

lemma cov_nonneg {n : ℕ} (x : Batch n) : 0 ≤ cov x := by
  unfold cov
  positivity

lemma ae_cov_ne (n : ℕ) (t : ℝ) : ∀ᵐ x ∂batchLaw n, cov x ≠ t := by
  have hm : MeasurableSet {x : Batch n | cov x ≠ t} :=
    (measurable_cov n) (measurableSet_singleton t).compl
  unfold batchLaw
  refine (Measure.ae_prod_iff_ae_ae hm).2 (Eventually.of_forall fun a => ?_)
  haveI : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
  set s : ℝ := t * ((n : ℝ) + 1) - ∑ i, (a i)^2 with hs
  have hfin : ({Real.sqrt s, -Real.sqrt s} : Set ℝ).Finite := Set.toFinite _
  have h0 := hfin.measure_zero (gaussianReal 0 1)
  have h1 : ∀ᵐ y ∂(gaussianReal 0 1), y ∉ ({Real.sqrt s, -Real.sqrt s} : Set ℝ) :=
    measure_eq_zero_iff_ae_notMem.1 h0
  filter_upwards [h1] with y hy hc
  apply hy
  have hc' : y^2 = s := by
    have h2 : ((∑ i, (a i)^2) + y^2) / ((n : ℝ) + 1) = t := hc
    rw [div_eq_iff hn] at h2
    rw [hs]; linarith
  rw [← hc', Real.sqrt_sq_eq_abs]
  rcases abs_choice y with h | h
  · left; exact h.symm
  · right; simp [h]

lemma optimal_iff {n : ℕ} (x : Batch n) (hc : 0 < cov x) (μ : ℝ) (_h0 : 0 < μ) (h1 : μ < 1)
    (w : ℝ) : Optimal μ x w ↔ w = fit μ x := by
  have hfit : fit μ x * cov x = 1 - μ := by
    unfold fit; field_simp
  have hpos : 0 < fit μ x := div_pos (by linarith) hc
  have hfeas : |fit μ x * cov x - 1| ≤ μ := by
    rw [hfit, abs_le]; constructor <;> linarith
  have hlow : ∀ v : ℝ, |v * cov x - 1| ≤ μ → fit μ x ≤ v := by
    intro v hv
    have := (abs_le.1 hv).1
    refine le_of_mul_le_mul_right ?_ hc
    linarith
  constructor
  · rintro ⟨hw, hmin⟩
    have h2 := hlow w hw
    have h3 := hmin _ hfeas
    rw [abs_of_pos hpos] at h3
    exact le_antisymm ((le_abs_self w).trans h3) h2
  · rintro rfl
    refine ⟨hfeas, fun v hv => ?_⟩
    rw [abs_of_pos hpos]
    exact (hlow v hv).trans (le_abs_self v)

end OMA_Helpers

open OMA.S_mo_247468_c2 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_247468_c2.main := by
  intro n
  refine ⟨?_, fun C hC => ?_⟩
  · filter_upwards [ae_cov_ne n 0] with x hx μ h0 h1 w
    exact optimal_iff x (lt_of_le_of_ne (cov_nonneg x) hx.symm) μ h0 h1 w
  · have hm1 : Measurable fun z : Batch n × Batch n => cov z.1 :=
      (measurable_cov n).comp measurable_fst
    have hm2 : Measurable fun z : Batch n × Batch n => cov z.2 :=
      (measurable_cov n).comp measurable_snd
    have hmeas : ∀ μ : ℝ, MeasurableSet
        {z : Batch n × Batch n | |fit μ z.1 * cov z.2 - 1| ≤ C * μ} := by
      intro μ
      unfold fit
      refine measurableSet_le ?_ measurable_const
      exact (((measurable_const.div hm1).mul hm2).sub measurable_const).abs
    have hne0 : ∀ᵐ z ∂(batchLaw n).prod (batchLaw n), cov z.1 ≠ 0 :=
      Measure.quasiMeasurePreserving_fst.ae (ae_cov_ne n 0)
    have hne : ∀ᵐ z ∂(batchLaw n).prod (batchLaw n), cov z.2 ≠ cov z.1 := by
      have hs : MeasurableSet {z : Batch n × Batch n | cov z.2 ≠ cov z.1} :=
        (measurableSet_eq_fun hm2 hm1).compl
      exact (Measure.ae_prod_iff_ae_ae hs).2 (Eventually.of_forall fun a => ae_cov_ne n (cov a))
    have key := tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure (𝓝[>] (0:ℝ))
      (μ := (batchLaw n).prod (batchLaw n)) (A := ∅) MeasurableSet.empty hmeas ?_
    · simpa using key
    · filter_upwards [hne0, hne] with z h0 h1
      have hcont : Continuous fun μ : ℝ => |fit μ z.1 * cov z.2 - 1| - C * μ := by
        unfold fit; fun_prop
      have hpos : 0 < |fit 0 z.1 * cov z.2 - 1| - C * 0 := by
        rw [mul_zero, sub_zero, abs_pos]
        unfold fit
        intro h
        apply h1
        field_simp at h
        linarith
      have hev : ∀ᶠ μ in 𝓝[>] (0:ℝ), 0 < |fit μ z.1 * cov z.2 - 1| - C * μ :=
        (hcont.continuousAt.eventually (lt_mem_nhds hpos)).filter_mono nhdsWithin_le_nhds
      filter_upwards [hev] with μ hμ
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
      linarith
