import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R3_H2_R1
import Mathlib

open MeasureTheory Filter Set

namespace Lane4YangMillsH2

private lemma ofScalars_norm_eq (a : ℕ → ℝ) (ha_nonneg : ∀ n, 0 ≤ a n) (n : ℕ) :
    ‖FormalMultilinearSeries.ofScalars ℂ (fun k => (a k : ℂ)) n‖ = a n := by
  let P : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (fun k => (a k : ℂ))
  apply le_antisymm
  · refine ContinuousMultilinearMap.opNorm_le_bound (ha_nonneg n) fun x => ?_
    have h1 : P n x = (a n : ℂ) * ∏ i : Fin n, x i := by
      simp [P, FormalMultilinearSeries.ofScalars, ContinuousMultilinearMap.mkPiAlgebraFin_apply,
        List.ofFn_eq_map, Finset.prod_eq_multiset_prod]
    rw [h1, norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha_nonneg n), norm_prod]
  · have h1 := ContinuousMultilinearMap.le_opNorm (P n) (fun _ : Fin n => (1 : ℂ))
    have h2 : P n (fun _ : Fin n => (1 : ℂ)) = (a n : ℂ) := by simp [P]
    rw [h2, Complex.norm_real, Real.norm_of_nonneg (ha_nonneg n)] at h1
    simpa only [norm_one, Finset.prod_const_one, mul_one] using h1

private lemma hasFPowerSeries_ofScalars (a : ℕ → ℝ) (ha_nonneg : ∀ n, 0 ≤ a n)
    (C : ℝ) (ha_le : ∀ n, a n ≤ C) (F : ℂ → ℂ)
    (hF_hasSum : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ => z ^ n * (a n : ℂ)) (F z)) :
    HasFPowerSeriesOnBall F (FormalMultilinearSeries.ofScalars ℂ (fun n => (a n : ℂ))) 0 1 := by
  let P : FormalMultilinearSeries ℂ ℂ ℂ := FormalMultilinearSeries.ofScalars ℂ (fun n => (a n : ℂ))
  have hP_rad : (1 : ENNReal) ≤ P.radius := by
    refine FormalMultilinearSeries.le_radius_of_bound P C fun n => ?_
    rw [ofScalars_norm_eq a ha_nonneg n]
    simpa using ha_le n
  refine ⟨hP_rad, zero_lt_one, fun {y} hy => ?_⟩
  have hy' : ‖y‖ < 1 := by
    have h1 : edist y 0 < 1 := Metric.mem_eball.mp hy
    rw [edist_zero_right, ← ofReal_norm] at h1
    exact (ENNReal.ofReal_lt_one).mp h1
  rw [zero_add]
  refine (hF_hasSum y hy').congr_fun fun n => ?_
  simp

private lemma radius_bound_of_differentiableOn (P : FormalMultilinearSeries ℂ ℂ ℂ)
    (r r' R : NNReal) (hr_lt : r < r') (hr'_lt : (r' : ℝ) < R) (F : ℂ → ℂ)
    (hdiff : DifferentiableOn ℂ F (Metric.ball 0 (R : ℝ)))
    (hP_ball : HasFPowerSeriesOnBall F P 0 1) :
    ∃ K : ℝ, ∀ n : ℕ, ‖P n‖ * (r : ℝ) ^ n ≤ K := by
  have hr'_pos : (0 : ℝ) < (r' : ℝ) := lt_of_le_of_lt r.coe_nonneg hr_lt
  have hsub : Metric.closedBall (0 : ℂ) (r' : ℝ) ⊆ Metric.ball (0 : ℂ) (R : ℝ) :=
    Metric.closedBall_subset_ball hr'_lt
  have hdiff_cl : DiffContOnCl ℂ F (Metric.ball 0 (r' : ℝ)) := by
    refine ⟨hdiff.mono (Metric.ball_subset_closedBall.trans hsub), ?_⟩
    rw [closure_ball 0 hr'_pos.ne']
    exact (hdiff.mono hsub).continuousOn
  have hQ_ball : HasFPowerSeriesOnBall F (cauchyPowerSeries F 0 r') 0 (r' : ENNReal) := by
    simpa [ENNReal.ofReal_coe_nnreal] using hdiff_cl.hasFPowerSeriesOnBall hr'_pos
  have hPQ : P = cauchyPowerSeries F 0 r' :=
    hP_ball.hasFPowerSeriesAt.eq_formalMultilinearSeries hQ_ball.hasFPowerSeriesAt
  have hr_lt_rad : (r : ENNReal) < P.radius := by
    rw [hPQ]
    exact lt_of_lt_of_le (ENNReal.coe_lt_coe.mpr hr_lt) hQ_ball.r_le
  have hsumm_P : Summable (fun n : ℕ => ‖P n‖ * (r : ℝ) ^ n) :=
    P.summable_norm_mul_pow hr_lt_rad
  obtain ⟨K, hK⟩ := hsumm_P.tendsto_atTop_zero.bddAbove_range
  exact ⟨K, fun n => hK ⟨n, rfl⟩⟩

private lemma abstract_cauchy_pringsheim {α : Type*} [MeasurableSpace α]
    (time : α → ℝ) (htime : Measurable time)
    (μ : Measure α) [IsFiniteMeasure μ] (b : ℝ) (F : ℂ → ℂ)
    (hb : 0 < b)
    (hdiff : DifferentiableOn ℂ F (Metric.ball 0 (Real.exp b)))
    (hF : ∀ z : ℂ, ‖z‖ < 1 →
      F z = ∫ p in {p : α | 0 < time p},
        ((1 : ℂ) - z * (Real.exp (-time p) : ℂ))⁻¹ ∂μ) :
    ∃ K : ℝ, ∀ n : ℕ,
      (∫ p in {p : α | 0 < time p}, Real.exp (-time p) ^ n ∂μ) ≤
        K * Real.exp (-(b / 2)) ^ n := by
  let S : Set α := {p : α | 0 < time p}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const htime
  let ν : Measure α := μ.restrict S
  have : IsFiniteMeasure ν := inferInstance
  let a : ℕ → ℝ := fun n => ∫ p, Real.exp (-time p) ^ n ∂ν
  have ha_nonneg : ∀ n, 0 ≤ a n := fun n => integral_nonneg fun p => by positivity
  have hexp_le : ∀ p ∈ S, Real.exp (-time p) ≤ 1 := fun p hp =>
    Real.exp_le_one_iff.mpr (by have hp' : 0 < time p := hp; linarith)
  have ha_le : ∀ n, a n ≤ (ν Set.univ).toReal := by
    intro n
    have hle : ∀ᵐ p ∂ν, Real.exp (-time p) ^ n ≤ (1 : ℝ) := by
      filter_upwards [ae_restrict_mem hS_meas] with p hp
      exact pow_le_one₀ (Real.exp_nonneg _) (hexp_le p hp)
    calc a n = ∫ p, Real.exp (-time p) ^ n ∂ν := rfl
      _ ≤ ∫ _p, (1 : ℝ) ∂ν := by
          refine integral_mono_ae ?_ (integrable_const 1) hle
          refine Integrable.mono' (integrable_const (1 : ℝ)) ?_ ?_
          · exact ((Real.continuous_exp.comp continuous_neg).pow n).measurable.comp htime |>.aestronglyMeasurable
          · filter_upwards [ae_restrict_mem hS_meas] with p hp
            rw [Real.norm_of_nonneg (by positivity)]
            exact pow_le_one₀ (Real.exp_nonneg _) (hexp_le p hp)
      _ = (ν Set.univ).toReal := by simp [Measure.real]
  have hF_hasSum : ∀ z : ℂ, ‖z‖ < 1 → HasSum (fun n : ℕ => z ^ n * (a n : ℂ)) (F z) := by
    intro z hz
    have hgeom : ∀ᵐ p ∂ν,
        HasSum (fun n : ℕ => z ^ n * ((Real.exp (-time p) ^ n : ℝ) : ℂ))
          (((1 : ℂ) - z * (Real.exp (-time p) : ℂ))⁻¹) := by
      filter_upwards [ae_restrict_mem hS_meas] with p hp
      have hnorm : ‖z * (Real.exp (-time p) : ℂ)‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _)]
        calc ‖z‖ * Real.exp (-time p) ≤ ‖z‖ * 1 :=
              mul_le_mul_of_nonneg_left (hexp_le p hp) (norm_nonneg z)
          _ = ‖z‖ := mul_one _
          _ < 1 := hz
      refine (hasSum_geometric_of_norm_lt_one hnorm).congr_fun fun n => ?_
      rw [mul_pow, Complex.ofReal_pow]
    have hint_n : ∀ n : ℕ, Integrable (fun p => z ^ n * ((Real.exp (-time p) ^ n : ℝ) : ℂ)) ν := by
      intro n
      refine Integrable.mono' (integrable_const (‖z‖ ^ n)) ?_ ?_
      · have hm : Measurable (fun p => z ^ n * ((Real.exp (-time p) ^ n : ℝ) : ℂ)) :=
          measurable_const.mul (Complex.continuous_ofReal.measurable.comp
            (((Real.continuous_exp.comp continuous_neg).pow n).measurable.comp htime))
        exact hm.aestronglyMeasurable
      · filter_upwards [ae_restrict_mem hS_meas] with p hp
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        calc ‖z‖ ^ n * Real.exp (-time p) ^ n ≤ ‖z‖ ^ n * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ (Real.exp_nonneg _) (hexp_le p hp)) (by positivity)
          _ = ‖z‖ ^ n := mul_one _
    have hsumm : Summable (fun n : ℕ => ∫ p, ‖z ^ n * ((Real.exp (-time p) ^ n : ℝ) : ℂ)‖ ∂ν) := by
      refine Summable.of_nonneg_of_le (fun n => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
        ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_right (ν Set.univ).toReal)
      have hle : ∀ᵐ p ∂ν, ‖z ^ n * ((Real.exp (-time p) ^ n : ℝ) : ℂ)‖ ≤ ‖z‖ ^ n := by
        filter_upwards [ae_restrict_mem hS_meas] with p hp
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        calc ‖z‖ ^ n * Real.exp (-time p) ^ n ≤ ‖z‖ ^ n * 1 :=
              mul_le_mul_of_nonneg_left (pow_le_one₀ (Real.exp_nonneg _) (hexp_le p hp)) (by positivity)
          _ = ‖z‖ ^ n := mul_one _
      calc (∫ p, ‖z ^ n * ((Real.exp (-time p) ^ n : ℝ) : ℂ)‖ ∂ν)
          ≤ ∫ _p, ‖z‖ ^ n ∂ν := integral_mono_ae (hint_n n).norm (integrable_const _) hle
        _ = ‖z‖ ^ n * (ν Set.univ).toReal := by simp [Measure.real, mul_comm]
    have hhas := hasSum_integral_of_summable_integral_norm hint_n hsumm
    have htsum_eq : (∫ p, ∑' n : ℕ, z ^ n * ((Real.exp (-time p) ^ n : ℝ) : ℂ) ∂ν) = F z := by
      rw [hF z hz]
      refine integral_congr_ae ?_
      filter_upwards [hgeom] with p hp
      exact hp.tsum_eq
    rw [htsum_eq] at hhas
    refine hhas.congr_fun fun n => ?_
    rw [integral_const_mul, integral_complex_ofReal]
  have hP := hasFPowerSeries_ofScalars a ha_nonneg (ν Set.univ).toReal ha_le F hF_hasSum
  let r : NNReal := ⟨Real.exp (b / 2), (Real.exp_pos _).le⟩
  let r' : NNReal := ⟨Real.exp (3 * b / 4), (Real.exp_pos _).le⟩
  let R : NNReal := ⟨Real.exp b, (Real.exp_pos _).le⟩
  have hr_lt : r < r' := NNReal.coe_lt_coe.mp (Real.exp_lt_exp.mpr (by linarith))
  have hr'_lt : (r' : ℝ) < (R : ℝ) := Real.exp_lt_exp.mpr (by linarith)
  obtain ⟨K, hK⟩ := radius_bound_of_differentiableOn
    (FormalMultilinearSeries.ofScalars ℂ (fun n => (a n : ℂ))) r r' R hr_lt hr'_lt F hdiff hP
  refine ⟨K, fun n => ?_⟩
  have hn_le : a n * Real.exp (b / 2) ^ n ≤ K := by
    have h := hK n
    rw [ofScalars_norm_eq a ha_nonneg n] at h
    exact h
  have hinv : Real.exp (b / 2) * Real.exp (-(b / 2)) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hinv_pow : Real.exp (b / 2) ^ n * Real.exp (-(b / 2)) ^ n = 1 := by
    rw [← mul_pow, hinv, one_pow]
  calc a n = a n * (Real.exp (b / 2) ^ n * Real.exp (-(b / 2)) ^ n) := by rw [hinv_pow, mul_one]
    _ = (a n * Real.exp (b / 2) ^ n) * Real.exp (-(b / 2)) ^ n := by ring
    _ ≤ K * Real.exp (-(b / 2)) ^ n :=
        mul_le_mul_of_nonneg_right hn_le (by positivity)

end Lane4YangMillsH2

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R3_H2_R1.H2 := by
  intro μ _ b F hb hdiff hF
  have htime : Measurable OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time :=
    (EuclideanSpace.proj OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.timeAxis).continuous.measurable
  exact Lane4YangMillsH2.abstract_cauchy_pringsheim
    OMA.S_wpc_yang_mills_existence_and_mass_gap.YangMills.time htime μ b F hb hdiff hF
