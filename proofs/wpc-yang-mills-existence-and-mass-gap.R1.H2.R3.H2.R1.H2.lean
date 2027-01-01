import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R3_H2_R1
import Mathlib

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R3.H2.R1.H2: hypothesis H2 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R3.H2.R1

/-!
# Cauchy-Pringsheim Coefficient Bound for Positive-Energy Laplace Moments

Proves `OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R3_H2_R1.H2`: for any finite measure
`μ` on `Spacetime`, if `F : ℂ → ℂ` is holomorphic on `Metric.ball 0 (Real.exp b)` (`b > 0`) and
agrees on the open unit disk with the resolvent integral
`z ↦ ∫ p in {p | 0 < time p}, (1 - z * exp (-time p))⁻¹ ∂μ`, then the positive-energy Laplace
moments satisfy `∫ p in {p | 0 < time p}, exp (-time p)^n ∂μ ≤ K * exp (-(b / 2))^n` for all `n`.
-/

namespace YM31H2Proof

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills MeasureTheory Set Complex

private lemma continuous_time : Continuous (time : Spacetime → ℝ) := by
  unfold time
  exact PiLp.continuous_apply 2 (fun _ : Axis => ℝ) timeAxis

private lemma measurableSet_posTime : MeasurableSet {p : Spacetime | 0 < time p} :=
  (isOpen_lt continuous_const continuous_time).measurableSet

private lemma norm_exp_neg_time_le_one {p : Spacetime} (hp : 0 < time p) :
    Real.exp (-time p) ≤ 1 := by
  exact Real.exp_le_one_iff.mpr (by linarith)

private lemma resolvent_eq_tsum (μ : Measure Spacetime) [IsFiniteMeasure μ]
    (z : ℂ) (hz : ‖z‖ < 1) :
    (∫ p in {p : Spacetime | 0 < time p},
      ((1 : ℂ) - z * (Real.exp (-time p) : ℂ))⁻¹ ∂μ) =
    ∑' n : ℕ, ((∫ p in {p : Spacetime | 0 < time p}, Real.exp (-time p) ^ n ∂μ : ℝ) : ℂ) * z ^ n := by
  set S : Set Spacetime := {p : Spacetime | 0 < time p}
  set ν : Measure Spacetime := μ.restrict S
  have hS : MeasurableSet S := measurableSet_posTime
  let g : ℕ → Spacetime → ℂ := fun n p => ((Real.exp (-time p) ^ n : ℝ) : ℂ) * z ^ n
  have hg_meas : ∀ n : ℕ, AEStronglyMeasurable (g n) ν := by
    intro n
    have hcont : Continuous (g n) := by
      unfold g
      exact (Complex.continuous_ofReal.comp
        ((Real.continuous_exp.comp continuous_time.neg).pow n)).mul continuous_const
    exact hcont.aestronglyMeasurable
  have hg_lintegral_le : ∀ n : ℕ, ∫⁻ p, ‖g n p‖ₑ ∂ν ≤ ENNReal.ofReal (‖z‖ ^ n) * ν Set.univ := by
    intro n
    have hle : ∀ᵐ p ∂ν, ‖g n p‖ₑ ≤ ENNReal.ofReal (‖z‖ ^ n) := by
      filter_upwards [ae_restrict_mem hS] with p hp
      have hexp_pos : 0 ≤ Real.exp (-time p) := (Real.exp_pos _).le
      have hexp_le : Real.exp (-time p) ≤ 1 := norm_exp_neg_time_le_one hp
      have hnorm : ‖g n p‖ ≤ ‖z‖ ^ n := by
        dsimp only [g]
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hexp_pos n), norm_pow]
        calc Real.exp (-time p) ^ n * ‖z‖ ^ n
            ≤ 1 ^ n * ‖z‖ ^ n := by gcongr
          _ = ‖z‖ ^ n := by simp
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal hnorm
    calc ∫⁻ p, ‖g n p‖ₑ ∂ν
        ≤ ∫⁻ _p, ENNReal.ofReal (‖z‖ ^ n) ∂ν := lintegral_mono_ae hle
      _ = ENNReal.ofReal (‖z‖ ^ n) * ν Set.univ := lintegral_const _
  have hsum_ne_top : ∑' n : ℕ, ∫⁻ p, ‖g n p‖ₑ ∂ν ≠ ⊤ := by
    have hle_sum :
        (∑' n : ℕ, ∫⁻ p, ‖g n p‖ₑ ∂ν) ≤ (∑' n : ℕ, ENNReal.ofReal (‖z‖ ^ n)) * ν Set.univ := by
      rw [← ENNReal.tsum_mul_right]
      exact ENNReal.tsum_le_tsum hg_lintegral_le
    refine ne_top_of_le_ne_top ?_ hle_sum
    have hsumm : Summable (fun n : ℕ => ‖z‖ ^ n) :=
      summable_geometric_of_lt_one (norm_nonneg z) hz
    have h1 : (∑' n : ℕ, ENNReal.ofReal (‖z‖ ^ n)) ≠ ⊤ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => pow_nonneg (norm_nonneg z) n) hsumm]
      exact ENNReal.ofReal_ne_top
    exact ENNReal.mul_ne_top h1 (measure_ne_top ν Set.univ)
  have hpt : ∀ᵐ p ∂ν, ((1 : ℂ) - z * (Real.exp (-time p) : ℂ))⁻¹ = ∑' n : ℕ, g n p := by
    filter_upwards [ae_restrict_mem hS] with p hp
    have hexp_pos : 0 ≤ Real.exp (-time p) := (Real.exp_pos _).le
    have hexp_le : Real.exp (-time p) ≤ 1 := norm_exp_neg_time_le_one hp
    have hzn : ‖z * (Real.exp (-time p) : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hexp_pos]
      calc ‖z‖ * Real.exp (-time p) ≤ ‖z‖ * 1 := by gcongr
        _ = ‖z‖ := mul_one _
        _ < 1 := hz
    have hgeom := (tsum_geometric_of_norm_lt_one hzn).symm
    rw [hgeom]
    congr 1
    funext n
    dsimp only [g]
    rw [mul_pow, Complex.ofReal_pow, mul_comm]
  calc (∫ p, ((1 : ℂ) - z * (Real.exp (-time p) : ℂ))⁻¹ ∂ν)
      = ∫ p, (∑' n : ℕ, g n p) ∂ν := integral_congr_ae hpt
    _ = ∑' n : ℕ, ∫ p, g n p ∂ν := MeasureTheory.integral_tsum hg_meas hsum_ne_top
    _ = ∑' n : ℕ, ((∫ p, Real.exp (-time p) ^ n ∂ν : ℝ) : ℂ) * z ^ n := by
      congr 1
      funext n
      dsimp only [g]
      rw [MeasureTheory.integral_mul_const]
      congr 1
      have hint_a : Integrable (fun x : Spacetime => Real.exp (-time x) ^ n) ν := by
        refine Integrable.mono' (integrable_const (1 : ℝ))
          ((Real.continuous_exp.comp continuous_time.neg).pow n).aestronglyMeasurable ?_
        filter_upwards [ae_restrict_mem hS] with x hx
        rw [Real.norm_of_nonneg (pow_nonneg (Real.exp_pos _).le n)]
        exact pow_le_one₀ (Real.exp_pos _).le (norm_exp_neg_time_le_one hx)
      exact Complex.ofRealCLM.integral_comp_comm hint_a

private lemma hasFPowerSeriesAt_of_moments (μ : Measure Spacetime) [IsFiniteMeasure μ]
    (F : ℂ → ℂ)
    (hF : ∀ z : ℂ, ‖z‖ < 1 →
      F z = ∫ p in {p : Spacetime | 0 < time p},
        ((1 : ℂ) - z * (Real.exp (-time p) : ℂ))⁻¹ ∂μ) :
    HasFPowerSeriesAt F
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n : ℕ => ((∫ p in {p : Spacetime | 0 < time p}, Real.exp (-time p) ^ n ∂μ : ℝ) : ℂ)))
      0 := by
  set S : Set Spacetime := {p : Spacetime | 0 < time p}
  set ν : Measure Spacetime := μ.restrict S
  have hS : MeasurableSet S := measurableSet_posTime
  let a : ℕ → ℝ := fun n => ∫ p, Real.exp (-time p) ^ n ∂ν
  let p : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun n => (a n : ℂ))
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := fun n =>
    integral_nonneg (fun x => pow_nonneg (Real.exp_pos _).le n)
  have ha_le : ∀ n : ℕ, a n ≤ ν.real Set.univ := by
    intro n
    have hint_const : Integrable (fun _ : Spacetime => (1 : ℝ)) ν := integrable_const 1
    have hint_a : Integrable (fun x : Spacetime => Real.exp (-time x) ^ n) ν := by
      refine Integrable.mono' hint_const
        ((Real.continuous_exp.comp continuous_time.neg).pow n).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hS] with x hx
      rw [Real.norm_of_nonneg (pow_nonneg (Real.exp_pos _).le n)]
      exact pow_le_one₀ (Real.exp_pos _).le (norm_exp_neg_time_le_one hx)
    have hle : ∀ᵐ x ∂ν, Real.exp (-time x) ^ n ≤ 1 := by
      filter_upwards [ae_restrict_mem hS] with x hx
      exact pow_le_one₀ (Real.exp_pos _).le (norm_exp_neg_time_le_one hx)
    calc a n ≤ ∫ _x, (1 : ℝ) ∂ν := integral_mono_ae hint_a hint_const hle
      _ = ν.real Set.univ := by simp
  have hp_norm : ∀ n : ℕ, ‖p n‖ ≤ ν.real Set.univ := by
    intro n
    have hpn : ‖p n‖ ≤ ‖(a n : ℂ)‖ := by
      refine ContinuousMultilinearMap.opNorm_le_bound (norm_nonneg _) (fun m => ?_)
      have hlp : ∀ l : List ℂ, ‖l.prod‖ = (l.map norm).prod := fun l => by
        induction l with
        | nil => simp
        | cons x xs ih => simp [ih]
      simp only [p, FormalMultilinearSeries.ofScalars, smul_apply,
        ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul, norm_mul, hlp, List.map_ofFn]
      simp only [Complex.norm_real, Finset.prod_eq_multiset_prod, Fin.univ_val_map]
      exact le_rfl
    calc ‖p n‖ ≤ ‖(a n : ℂ)‖ := hpn
      _ = a n := by rw [Complex.norm_real, Real.norm_of_nonneg (ha_nonneg n)]
      _ ≤ ν.real Set.univ := ha_le n
  have hr : (1 : ENNReal) ≤ p.radius := by
    refine FormalMultilinearSeries.le_radius_of_bound p (ν.real Set.univ) (fun n => ?_)
    simpa using hp_norm n
  refine ⟨1, ?_⟩
  exact {
    r_le := hr
    r_pos := zero_lt_one
    hasSum := by
      intro y hy
      have hy_lt : ‖y‖ < 1 := by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_one] at hy
        exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hy
      have hsumm_norm : Summable (fun n : ℕ => ‖(a n : ℂ) * y ^ n‖) := by
        refine Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => ?_)
          ((summable_geometric_of_lt_one (norm_nonneg y) hy_lt).mul_left (ν.real Set.univ))
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha_nonneg n), norm_pow]
        exact mul_le_mul_of_nonneg_right (ha_le n) (pow_nonneg (norm_nonneg y) n)
      have hhs : HasSum (fun n : ℕ => (a n : ℂ) * y ^ n) (F y) := by
        rw [hF y hy_lt, resolvent_eq_tsum μ y hy_lt]
        exact hsumm_norm.of_norm.hasSum
      simpa [p, FormalMultilinearSeries.ofScalars, zero_add, mul_comm] using hhs
  }

theorem ym31_h2_main : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R3_H2_R1.H2 := by
  intro μ _ b F hb hdiff hF
  set R : ℝ := Real.exp (b / 2)
  have hR_pos : 0 < R := Real.exp_pos (b / 2)
  have hR_lt : R < Real.exp b := Real.exp_lt_exp.mpr (by linarith)
  have hclosed_sub : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) (Real.exp b) :=
    Metric.closedBall_subset_ball hR_lt
  have hdiff_cl : DiffContOnCl ℂ F (Metric.ball (0 : ℂ) (⟨R, hR_pos.le⟩ : NNReal)) := by
    refine ⟨hdiff.mono (Metric.ball_subset_closedBall.trans hclosed_sub), ?_⟩
    exact hdiff.continuousOn.mono (Metric.closure_ball_subset_closedBall.trans hclosed_sub)
  have hps_cauchy : HasFPowerSeriesAt F (cauchyPowerSeries F 0 R) 0 := by
    have hball := hdiff_cl.hasFPowerSeriesOnBall (show (0 : NNReal) < ⟨R, hR_pos.le⟩ from hR_pos)
    exact hball.hasFPowerSeriesAt
  have hps_mom := hasFPowerSeriesAt_of_moments μ F hF
  have hseries_eq :
      cauchyPowerSeries F 0 R =
      FormalMultilinearSeries.ofScalars ℂ
        (fun n : ℕ => ((∫ p in {p : Spacetime | 0 < time p}, Real.exp (-time p) ^ n ∂μ : ℝ) : ℂ)) :=
    hps_cauchy.eq_formalMultilinearSeries hps_mom
  have hF_cont_sphere : ContinuousOn F (Metric.sphere (0 : ℂ) R) :=
    hdiff.continuousOn.mono (Metric.sphere_subset_closedBall.trans hclosed_sub)
  obtain ⟨K, hK_bound⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn hF_cont_sphere
  refine ⟨max K 0, fun n => ?_⟩
  set K' : ℝ := max K 0
  have hK'_nonneg : 0 ≤ K' := le_max_right K 0
  have hcoeff :
      ((∫ p in {p : Spacetime | 0 < time p}, Real.exp (-time p) ^ n ∂μ : ℝ) : ℂ) =
      cauchyPowerSeries F 0 R n (fun _ => 1) := by
    rw [hseries_eq]
    simp [FormalMultilinearSeries.ofScalars]
  have ha_nonneg : 0 ≤ ∫ p in {p : Spacetime | 0 < time p}, Real.exp (-time p) ^ n ∂μ :=
    integral_nonneg (fun p => pow_nonneg (Real.exp_pos _).le n)
  have hnorm_eq :
      (∫ p in {p : Spacetime | 0 < time p}, Real.exp (-time p) ^ n ∂μ) =
      ‖cauchyPowerSeries F 0 R n (fun _ => 1)‖ := by
    rw [← hcoeff, Complex.norm_real, Real.norm_of_nonneg ha_nonneg]
  rw [hnorm_eq, cauchyPowerSeries_apply]
  have hint_le :
      ‖∮ (z : ℂ) in C(0, R), (1 / (z - 0)) ^ n • (z - 0)⁻¹ • F z‖ ≤
      2 * Real.pi * R * (R⁻¹ ^ n * R⁻¹ * K') := by
    refine circleIntegral.norm_integral_le_of_norm_le_const hR_pos.le (fun z hz => ?_)
    have hz_norm : ‖z‖ = R := by simpa [Metric.mem_sphere] using hz
    have hFz : ‖F z‖ ≤ K' := (hK_bound z hz).trans (le_max_left K 0)
    simp only [sub_zero, one_div, smul_eq_mul, norm_mul, norm_pow, norm_inv, hz_norm]
    calc (R⁻¹) ^ n * (R⁻¹ * ‖F z‖)
        = (R⁻¹) ^ n * R⁻¹ * ‖F z‖ := by ring
      _ ≤ (R⁻¹) ^ n * R⁻¹ * K' := by gcongr
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hnorm_pref : ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  calc ‖(2 * (Real.pi : ℂ) * Complex.I)⁻¹ •
          ∮ (z : ℂ) in C(0, R), (1 / (z - 0)) ^ n • (z - 0)⁻¹ • F z‖
      = (2 * Real.pi)⁻¹ * ‖∮ (z : ℂ) in C(0, R), (1 / (z - 0)) ^ n • (z - 0)⁻¹ • F z‖ := by
        rw [norm_smul, hnorm_pref]
    _ ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * R * (R⁻¹ ^ n * R⁻¹ * K')) := by
        gcongr
    _ = K' * (R⁻¹) ^ n := by
        have hR_ne : R ≠ 0 := hR_pos.ne'
        have hpi_ne : 2 * Real.pi ≠ 0 := hpi_pos.ne'
        field_simp [hR_ne, hpi_ne]
    _ = K' * Real.exp (-(b / 2)) ^ n := by
        rw [show R⁻¹ = Real.exp (-(b / 2)) from (Real.exp_neg (b / 2)).symm]

end YM31H2Proof

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R3_H2_R1.H2 :=
  YM31H2Proof.ym31_h2_main
