import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R3_H1_R1
import Mathlib

-- Step wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R3.H1.R1.H2: hypothesis H2 of reduction wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R3.H1.R1

/-!
# Abstract Cauchy-Pringsheim Continuous-Time Exponential Decay (`R1.H2.R1.H2.R3.H1.R1.H2`)

Proves `OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R3_H1_R1.H2`: for any finite
measure `μ : Measure Spacetime` and `b > 0`, if the positive-energy spectral resolvent
`z ↦ ∫ p in {p | 0 < time p}, ((1 : ℂ) - z * (Real.exp (-time p) : ℂ))⁻¹ ∂μ` extends to a
holomorphic function `F` on `Metric.ball 0 (Real.exp b)`, then its continuous-time Laplace
transform decays exponentially at rate `b / 2`.
-/

namespace YM15CauchyPringsheim

open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills
open MeasureTheory Set Filter
open scoped Topology ENNReal

private lemma continuous_time : Continuous time :=
  PiLp.continuous_apply 2 _ timeAxis

private lemma measurableSet_posTime : MeasurableSet {p : Spacetime | 0 < time p} :=
  measurableSet_lt measurable_const continuous_time.measurable

private lemma exp_neg_time_le_one {p : Spacetime} (hp : 0 < time p) :
    Real.exp (-time p) ≤ 1 :=
  Real.exp_le_one_iff.mpr (by linarith)

private lemma integrableOn_exp_neg_pow (μ : Measure Spacetime) [IsFiniteMeasure μ] (n : ℕ) :
    IntegrableOn (fun p : Spacetime => Real.exp (-time p) ^ n) {p : Spacetime | 0 < time p} μ := by
  have hc : Continuous (fun p : Spacetime => Real.exp (-time p) ^ n) :=
    ((continuous_time.neg).rexp).pow n
  refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := μ) measurableSet_posTime] with p hp
  rw [Real.norm_of_nonneg (pow_nonneg (Real.exp_pos _).le _)]
  exact pow_le_one₀ (Real.exp_pos _).le (exp_neg_time_le_one hp)

private lemma integrableOn_exp_laplace (μ : Measure Spacetime) [IsFiniteMeasure μ]
    {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun p : Spacetime => Real.exp (t * (0 - time p)))
      {p : Spacetime | 0 < time p} μ := by
  have hc : Continuous (fun p : Spacetime => Real.exp (t * (0 - time p))) :=
    (continuous_const.mul (continuous_const.sub continuous_time)).rexp
  refine (integrable_const (1 : ℝ)).mono' hc.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem (μ := μ) measurableSet_posTime] with p hp
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos ht (by linarith))

private lemma hasFPowerSeriesOnBall_resolvent
    (μ : Measure Spacetime) [IsFiniteMeasure μ] (F : ℂ → ℂ)
    (hFeq : ∀ z : ℂ, ‖z‖ < 1 →
      F z = ∫ p in {p : Spacetime | 0 < time p},
        ((1 : ℂ) - z * (Real.exp (-time p) : ℂ))⁻¹ ∂μ) :
    HasFPowerSeriesOnBall F
      (FormalMultilinearSeries.ofScalars ℂ
        (fun n => ((∫ p in {p : Spacetime | 0 < time p}, Real.exp (-time p) ^ n ∂μ : ℝ) : ℂ)))
      0 1 := by
  set S : Set Spacetime := {p : Spacetime | 0 < time p}
  set a : ℕ → ℝ := fun n => ∫ p in S, Real.exp (-time p) ^ n ∂μ
  set ps : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun n => (a n : ℂ))
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := fun n =>
    setIntegral_nonneg measurableSet_posTime (fun _ _ => pow_nonneg (Real.exp_pos _).le _)
  have ha_le : ∀ n : ℕ, a n ≤ μ.real S := by
    intro n
    calc a n ≤ ∫ _ in S, (1 : ℝ) ∂μ := by
          refine setIntegral_mono_on (integrableOn_exp_neg_pow μ n) integrableOn_const
            measurableSet_posTime (fun p hp => pow_le_one₀ (Real.exp_pos _).le (exp_neg_time_le_one hp))
      _ = μ.real S := by simp
  refine ⟨?_, zero_lt_one, ?_⟩
  · refine FormalMultilinearSeries.le_radius_of_bound ps (μ.real S) (fun n => ?_)
    have hnorm : ‖ps n‖ ≤ ‖(a n : ℂ)‖ := by
      dsimp only [ps, FormalMultilinearSeries.ofScalars]
      rw [norm_smul]
      have hmk : ‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ‖ ≤ 1 :=
        ContinuousMultilinearMap.opNorm_le_bound zero_le_one (fun m => by
          simp only [ContinuousMultilinearMap.mkPiAlgebraFin_apply, one_mul, List.prod_ofFn]
          exact le_of_eq (norm_prod _ _))
      calc ‖(a n : ℂ)‖ * ‖ContinuousMultilinearMap.mkPiAlgebraFin ℂ n ℂ‖
          ≤ ‖(a n : ℂ)‖ * 1 := mul_le_mul_of_nonneg_left hmk (norm_nonneg _)
        _ = ‖(a n : ℂ)‖ := mul_one _
    calc ‖ps n‖ * (1 : ℝ) ^ n = ‖ps n‖ := by simp
      _ ≤ ‖(a n : ℂ)‖ := hnorm
      _ = a n := by rw [Complex.norm_real, Real.norm_of_nonneg (ha_nonneg n)]
      _ ≤ μ.real S := ha_le n
  · intro y hy
    have hy1 : ‖y‖ < 1 := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ← ENNReal.ofReal_one] at hy
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mp hy
    rw [zero_add, hFeq y hy1]
    let G : ℕ → Spacetime → ℂ := fun n p => (y * (Real.exp (-time p) : ℂ)) ^ n
    have hG_int : ∀ n : ℕ, Integrable (G n) (μ.restrict S) := by
      intro n
      have hc : Continuous (G n) :=
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_time.neg.rexp)).pow n
      refine (integrable_const (‖y‖ ^ n)).mono' hc.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem (μ := μ) measurableSet_posTime] with p hp
      simp only [G, norm_pow, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_of_le_one_right (norm_nonneg _) (exp_neg_time_le_one hp)) n
    have hG_norm_le : ∀ n : ℕ, ∫ p in S, ‖G n p‖ ∂μ ≤ ‖y‖ ^ n * μ.real S := by
      intro n
      calc ∫ p in S, ‖G n p‖ ∂μ
          ≤ ∫ _ in S, ‖y‖ ^ n ∂μ := by
            refine setIntegral_mono_on (hG_int n).norm integrableOn_const
              measurableSet_posTime (fun p hp => ?_)
            simp only [G, norm_pow, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (Real.exp_pos _).le]
            exact pow_le_pow_left₀ (by positivity)
              (mul_le_of_le_one_right (norm_nonneg _) (exp_neg_time_le_one hp)) n
        _ = ‖y‖ ^ n * μ.real S := by simp [mul_comm]
    have hG_sum : Summable (fun n : ℕ => ∫ p in S, ‖G n p‖ ∂μ) :=
      Summable.of_nonneg_of_le
        (fun n => setIntegral_nonneg measurableSet_posTime (fun _ _ => norm_nonneg _))
        hG_norm_le
        ((summable_geometric_of_lt_one (norm_nonneg y) hy1).mul_right (μ.real S))
    have hsum := hasSum_integral_of_summable_integral_norm hG_int hG_sum
    have htsum_eq : ∫ p in S, (∑' n : ℕ, G n p) ∂μ =
        ∫ p in S, ((1 : ℂ) - y * (Real.exp (-time p) : ℂ))⁻¹ ∂μ := by
      refine setIntegral_congr_fun measurableSet_posTime (fun p hp => ?_)
      have hnorm_lt : ‖y * (Real.exp (-time p) : ℂ)‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) (exp_neg_time_le_one hp)) hy1
      exact (hasSum_geometric_of_norm_lt_one hnorm_lt).tsum_eq
    rw [htsum_eq] at hsum
    refine hsum.congr_fun (fun n => ?_)
    have hps_n : ps n (fun _ => y) = (a n : ℂ) * y ^ n := by
      simpa only [smul_eq_mul] using FormalMultilinearSeries.ofScalars_apply_eq (fun k => (a k : ℂ)) y n
    rw [hps_n]
    have hG_n : (fun p : Spacetime => G n p) = fun p => y ^ n * ((Real.exp (-time p) ^ n : ℝ) : ℂ) := by
      funext p
      simp only [G, mul_pow, Complex.ofReal_pow]
    have hco : (∫ p in S, ((Real.exp (-time p) ^ n : ℝ) : ℂ) ∂μ) = (a n : ℂ) :=
      Complex.ofRealCLM.integral_comp_comm (integrableOn_exp_neg_pow μ n)
    rw [hG_n, integral_const_mul, hco, mul_comm]

theorem h2_main : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R3_H1_R1.H2 := by
  intro μ _ b F hb hF hFeq
  set S : Set Spacetime := {p : Spacetime | 0 < time p}
  set a : ℕ → ℝ := fun n => ∫ p in S, Real.exp (-time p) ^ n ∂μ
  have ha_nonneg : ∀ n : ℕ, 0 ≤ a n := fun n =>
    setIntegral_nonneg measurableSet_posTime (fun _ _ => pow_nonneg (Real.exp_pos _).le _)
  have hp := hasFPowerSeriesOnBall_resolvent μ F hFeq
  have hderiv : ∀ n : ℕ, iteratedDeriv n F 0 = (n.factorial : ℂ) * (a n : ℂ) := by
    intro n
    have hfac := hp.factorial_smul (1 : ℂ) n
    rw [iteratedDeriv_eq_iteratedFDeriv, ← hfac]
    have hval := FormalMultilinearSeries.ofScalars_apply_eq (fun k => (a k : ℂ)) (1 : ℂ) n
    simp only [one_pow, smul_eq_mul, mul_one] at hval
    rw [hval, nsmul_eq_mul]
  set R : ℝ := Real.exp (b / 2)
  have hR_pos : 0 < R := Real.exp_pos _
  have hR_lt : R < Real.exp b := Real.exp_lt_exp.mpr (half_lt_self hb)
  have hsub_cl : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) (Real.exp b) :=
    Metric.closedBall_subset_ball hR_lt
  have hdiff_cl : DiffContOnCl ℂ F (Metric.ball 0 R) := by
    refine ⟨hF.mono (Metric.ball_subset_ball hR_lt.le), ?_⟩
    rw [closure_ball (0 : ℂ) hR_pos.ne']
    exact (hF.mono hsub_cl).continuousOn
  have hcont_sph : ContinuousOn F (Metric.sphere (0 : ℂ) R) :=
    (hF.mono (Metric.sphere_subset_closedBall.trans hsub_cl)).continuousOn
  obtain ⟨C, hC⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn hcont_sph
  set K : ℝ := max C 0
  have hK_nonneg : 0 ≤ K := le_max_right C 0
  have hK_sph : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖F z‖ ≤ K := fun z hz =>
    (hC z hz).trans (le_max_left C 0)
  have ha_bound : ∀ n : ℕ, a n ≤ K * Real.exp (-(b / 2)) ^ n := by
    intro n
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR_pos hdiff_cl hK_sph
    rw [hderiv n, norm_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg (ha_nonneg n)] at hcauchy
    have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have hdiv : a n ≤ K / R ^ n := by
      have h1 : (n.factorial : ℝ) * a n ≤ (n.factorial : ℝ) * (K / R ^ n) := by
        simpa [mul_div_assoc] using hcauchy
      exact le_of_mul_le_mul_left h1 hfac_pos
    calc a n ≤ K / R ^ n := hdiv
      _ = K * (R⁻¹) ^ n := by rw [div_eq_mul_inv, inv_pow]
      _ = K * Real.exp (-(b / 2)) ^ n := by rw [show R⁻¹ = Real.exp (-(b / 2)) by exact (Real.exp_neg (b / 2)).symm]
  refine ⟨K * Real.exp (b / 2), fun t ht => ?_⟩
  set n : ℕ := Nat.floor t
  have hn_le : (n : ℝ) ≤ t := Nat.floor_le ht
  have ht_lt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
  have hint_le : (∫ p in S, Real.exp (t * (0 - time p)) ∂μ) ≤ a n := by
    refine setIntegral_mono_on (integrableOn_exp_laplace μ ht) (integrableOn_exp_neg_pow μ n)
      measurableSet_posTime (fun p hp => ?_)
    have hp' : 0 < time p := hp
    rw [← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc (∫ p in S, Real.exp (t * (0 - time p)) ∂μ)
      ≤ a n := hint_le
    _ ≤ K * Real.exp (-(b / 2)) ^ n := ha_bound n
    _ = K * Real.exp ((n : ℝ) * -(b / 2)) := by rw [← Real.exp_nat_mul]
    _ ≤ K * (Real.exp (b / 2) * Real.exp (-((b / 2) * t))) := by
        rw [← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hK_nonneg
        nlinarith
    _ = K * Real.exp (b / 2) * Real.exp (-((b / 2) * t)) := by ring

end YM15CauchyPringsheim

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R3_H1_R1.H2 :=
  YM15CauchyPringsheim.h2_main
