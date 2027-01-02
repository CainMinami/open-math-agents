-- Credit: @CainMinami
import OMAReductions.R_arxiv_2110_12482_R2_H2_R1

open OMA.S_arxiv_2110_12482 MeasureTheory Filter Topology
open scoped BigOperators ENNReal

namespace OMA.P_arxiv_2110_12482_R2_H2_R1_H2

private noncomputable def phase {d : ℕ} (x : Point d × ℝ) (ξ : Point d) : ℂ :=
  Complex.exp
    ((-2 * Real.pi * ((∑ j, x.1 j * ξ j) + x.2 * (∑ j, (ξ j)^2)) : ℝ) *
      Complex.I)

private lemma norm_phase {d : ℕ} (x : Point d × ℝ) (ξ : Point d) :
    ‖phase x ξ‖ = 1 := by
  unfold phase
  exact Complex.norm_exp_ofReal_mul_I _

private lemma continuous_phase_left {d : ℕ} (ξ : Point d) :
    Continuous (fun x : Point d × ℝ => phase x ξ) := by
  unfold phase
  refine Complex.continuous_exp.comp (Continuous.mul ?_ continuous_const)
  refine Complex.continuous_ofReal.comp (continuous_const.mul ?_)
  refine Continuous.add ?_ ?_
  · exact continuous_finsetSum _ fun j _ =>
      ((continuous_apply j).comp continuous_fst).mul continuous_const
  · exact continuous_snd.mul continuous_const

private lemma continuous_phase_right {d : ℕ} (x : Point d × ℝ) :
    Continuous (fun ξ : Point d => phase x ξ) := by
  unfold phase
  refine Complex.continuous_exp.comp (Continuous.mul ?_ continuous_const)
  refine Complex.continuous_ofReal.comp (continuous_const.mul ?_)
  refine Continuous.add ?_ ?_
  · exact continuous_finsetSum _ fun j _ =>
      continuous_const.mul (continuous_apply j)
  · exact continuous_const.mul (continuous_finsetSum _ fun j _ =>
      (continuous_apply j).pow 2)

private lemma continuous_extendCap {d : ℕ} {U : Set (Point d)} {h : Point d → ℂ}
    (hh : Integrable h (volume.restrict U)) :
    Continuous (extendCap U h) := by
  refine MeasureTheory.continuous_of_dominated (bound := fun ξ => ‖h ξ‖) ?_ ?_ hh.norm ?_
  · intro x
    exact hh.aestronglyMeasurable.mul (continuous_phase_right x).aestronglyMeasurable
  · intro x
    filter_upwards with ξ
    change ‖h ξ * phase x ξ‖ ≤ ‖h ξ‖
    rw [norm_mul, norm_phase, mul_one]
  · filter_upwards with ξ
    exact continuous_const.mul (continuous_phase_left ξ)

private lemma extendCap_congr_ae {d : ℕ} {U : Set (Point d)} {g f : Point d → ℂ}
    (heq : g =ᵐ[volume.restrict U] f) (x : Point d × ℝ) :
    extendCap U g x = extendCap U f x := by
  refine integral_congr_ae ?_
  filter_upwards [heq] with ξ hξ
  rw [hξ]

private lemma tendsto_extendCap_cut {d : ℕ} {U : Set (Point d)} {f : Point d → ℂ}
    (hf_meas : StronglyMeasurable f) (hf_int : Integrable f (volume.restrict U))
    (x : Point d × ℝ) :
    Tendsto
      (fun n : ℕ => extendCap U ({ξ | ‖f ξ‖ ≤ (n : ℝ)}.indicator f) x)
      atTop (nhds (extendCap U f x)) := by
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun ξ => ‖f ξ‖) ?_ hf_int.norm ?_ ?_
  · intro n
    have hset : MeasurableSet {ξ : Point d | ‖f ξ‖ ≤ (n : ℝ)} :=
      measurableSet_le hf_meas.measurable.norm measurable_const
    exact (hf_meas.indicator hset).aestronglyMeasurable.mul
      (continuous_phase_right x).aestronglyMeasurable
  · intro n
    filter_upwards with ξ
    change ‖({ξ | ‖f ξ‖ ≤ (n : ℝ)}.indicator f ξ) * phase x ξ‖ ≤ ‖f ξ‖
    rw [norm_mul, norm_phase, mul_one]
    by_cases h : ‖f ξ‖ ≤ (n : ℝ)
    · rw [Set.indicator_of_mem (show ξ ∈ {η | ‖f η‖ ≤ (n : ℝ)} from h)]
    · rw [Set.indicator_of_notMem (show ξ ∉ {η | ‖f η‖ ≤ (n : ℝ)} from h), norm_zero]
      exact norm_nonneg _
  · filter_upwards with ξ
    obtain ⟨N, hN⟩ := exists_nat_ge ‖f ξ‖
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hle : ‖f ξ‖ ≤ (n : ℝ) := hN.trans (Nat.cast_le.mpr hn)
    rw [Set.indicator_of_mem (show ξ ∈ {η | ‖f η‖ ≤ (n : ℝ)} from hle)]

private lemma enorm_le_eLpNorm_top_restrict_closedBall {d : ℕ}
    {F : Point d × ℝ → ℂ} (hF : Continuous F) {n : ℕ} {x : Point d × ℝ}
    (hx : x ∈ Metric.ball (0 : Point d × ℝ) (n : ℝ)) :
    ‖F x‖ₑ ≤ eLpNorm F ⊤ (volume.restrict (Metric.closedBall (0 : Point d × ℝ) (n : ℝ))) := by
  rw [eLpNorm_exponent_top]
  by_contra hlt
  push Not at hlt
  set y := eLpNormEssSup F (volume.restrict (Metric.closedBall (0 : Point d × ℝ) (n : ℝ)))
  have hopen : IsOpen {z : Point d × ℝ | y < ‖F z‖ₑ} :=
    isOpen_lt continuous_const (continuous_enorm.comp hF)
  have hV_open : IsOpen ({z : Point d × ℝ | y < ‖F z‖ₑ} ∩ Metric.ball (0 : Point d × ℝ) (n : ℝ)) :=
    hopen.inter Metric.isOpen_ball
  have hV_ne : ({z : Point d × ℝ | y < ‖F z‖ₑ} ∩ Metric.ball (0 : Point d × ℝ) (n : ℝ)).Nonempty :=
    ⟨x, hlt, hx⟩
  have hpos : 0 < volume ({z : Point d × ℝ | y < ‖F z‖ₑ} ∩ Metric.ball (0 : Point d × ℝ) (n : ℝ)) :=
    hV_open.measure_pos volume hV_ne
  have hae : ∀ᵐ z ∂(volume.restrict (Metric.closedBall (0 : Point d × ℝ) (n : ℝ))),
      ‖F z‖ₑ ≤ y := ae_le_eLpNormEssSup
  have hzero : volume.restrict (Metric.closedBall (0 : Point d × ℝ) (n : ℝ))
      {z : Point d × ℝ | y < ‖F z‖ₑ} = 0 := by
    rw [ae_iff] at hae
    convert hae using 2
    ext z
    simp [not_le]
  have hsub : {z : Point d × ℝ | y < ‖F z‖ₑ} ∩ Metric.ball (0 : Point d × ℝ) (n : ℝ) ⊆
      {z : Point d × ℝ | y < ‖F z‖ₑ} ∩ Metric.closedBall (0 : Point d × ℝ) (n : ℝ) :=
    Set.inter_subset_inter_right _ Metric.ball_subset_closedBall
  have hle0 : volume ({z : Point d × ℝ | y < ‖F z‖ₑ} ∩ Metric.ball (0 : Point d × ℝ) (n : ℝ)) ≤ 0 := by
    calc volume ({z : Point d × ℝ | y < ‖F z‖ₑ} ∩ Metric.ball (0 : Point d × ℝ) (n : ℝ))
        ≤ volume ({z : Point d × ℝ | y < ‖F z‖ₑ} ∩ Metric.closedBall (0 : Point d × ℝ) (n : ℝ)) :=
          measure_mono hsub
      _ = volume.restrict (Metric.closedBall (0 : Point d × ℝ) (n : ℝ))
            {z : Point d × ℝ | y < ‖F z‖ₑ} := by
          rw [Measure.restrict_apply hopen.measurableSet]
      _ = 0 := hzero
  exact hpos.not_ge hle0

private lemma solution_aux : OMA.R_arxiv_2110_12482_R2_H2_R1.H2 := by
  intro d k hk U hU p q hp hq g hg
  dsimp only
  let f : Fin k → Point d → ℂ := fun j => (hg j).aestronglyMeasurable.mk (g j)
  let cut : ℕ → Fin k → Point d → ℂ := fun n j => {ξ | ‖f j ξ‖ ≤ (n : ℝ)}.indicator (f j)
  have hf_meas : ∀ j, StronglyMeasurable (f j) := fun j =>
    (hg j).aestronglyMeasurable.stronglyMeasurable_mk
  have heq : ∀ j, g j =ᵐ[volume.restrict (U j)] f j := fun j =>
    (hg j).aestronglyMeasurable.ae_eq_mk
  have hfin : ∀ j, IsFiniteMeasure (volume.restrict (U j)) := fun j =>
    ⟨by rw [Measure.restrict_apply_univ]; exact (hU j).measure_lt_top⟩
  have hg_int : ∀ j, Integrable (g j) (volume.restrict (U j)) := fun j => by
    have := hfin j
    exact memLp_one_iff_integrable.mp ((hg j).mono_exponent hp)
  have hf_int : ∀ j, Integrable (f j) (volume.restrict (U j)) := fun j =>
    (hg_int j).congr (heq j)
  have hcut_int : ∀ n j, Integrable (cut n j) (volume.restrict (U j)) := fun n j => by
    have hset : MeasurableSet {ξ : Point d | ‖f j ξ‖ ≤ (n : ℝ)} :=
      measurableSet_le (hf_meas j).measurable.norm measurable_const
    exact (hf_int j).indicator hset
  let F : Point d × ℝ → ℂ := fun x => ∏ j, extendCap (U j) (g j) x
  let Fn : ℕ → Point d × ℝ → ℂ := fun n x => ∏ j, extendCap (U j) (cut n j) x
  have hFn_cont : ∀ n, Continuous (Fn n) := fun n =>
    continuous_finsetProd _ fun j _ => continuous_extendCap (hcut_int n j)
  have hFn_tendsto : ∀ x, Tendsto (fun n => Fn n x) atTop (nhds (F x)) := fun x => by
    refine tendsto_finsetProd _ fun j _ => ?_
    rw [extendCap_congr_ae (heq j) x]
    exact tendsto_extendCap_cut (hf_meas j) (hf_int j) x
  set r : ℝ≥0∞ := q / (k : ℝ≥0∞)
  set M : ℝ≥0∞ :=
    ⨆ n : ℕ, eLpNorm (Fn n) r (volume.restrict (Metric.closedBall (0 : Point d × ℝ) (n : ℝ)))
  have hk0 : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hktop : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
  by_cases hqtop : q = ⊤
  · have hr : r = ⊤ := by
      simp [r, hqtop, ENNReal.top_div_of_ne_top hktop]
    rw [hr, eLpNorm_exponent_top]
    refine essSup_le_of_ae_le M (Eventually.of_forall fun x => ?_)
    obtain ⟨N, hN⟩ := exists_nat_gt (dist x (0 : Point d × ℝ))
    have h_ev : ∀ᶠ n : ℕ in atTop, ‖Fn n x‖ₑ ≤ M := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hx : x ∈ Metric.ball (0 : Point d × ℝ) (n : ℝ) := by
        rw [Metric.mem_ball]
        exact hN.trans_le (Nat.cast_le.mpr hn)
      calc ‖Fn n x‖ₑ
          ≤ eLpNorm (Fn n) ⊤ (volume.restrict (Metric.closedBall (0 : Point d × ℝ) (n : ℝ))) :=
            enorm_le_eLpNorm_top_restrict_closedBall (hFn_cont n) hx
        _ ≤ M := by
            rw [← hr]
            exact le_iSup (fun m : ℕ =>
              eLpNorm (Fn m) r (volume.restrict (Metric.closedBall (0 : Point d × ℝ) (m : ℝ)))) n
    exact le_of_tendsto (continuous_enorm.continuousAt.tendsto.comp (hFn_tendsto x)) h_ev
  · have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
    have hr0 : r ≠ 0 := by
      simp [r, ENNReal.div_eq_inv_mul, hq0, hktop]
    have hrtop : r ≠ ⊤ := ENNReal.div_ne_top hqtop hk0
    have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hrtop]
    let h : ℕ → Point d × ℝ → ℝ≥0∞ := fun n =>
      (Metric.closedBall (0 : Point d × ℝ) (n : ℝ)).indicator (fun x => ‖Fn n x‖ₑ ^ r.toReal)
    have hh_meas : ∀ n, Measurable (h n) := fun n =>
      ((continuous_enorm.comp (hFn_cont n)).measurable.pow_const r.toReal).indicator
        measurableSet_closedBall
    have hh_tendsto : ∀ x, Tendsto (fun n => h n x) atTop (nhds (‖F x‖ₑ ^ r.toReal)) := fun x => by
      obtain ⟨N, hN⟩ := exists_nat_ge (dist x (0 : Point d × ℝ))
      have ht : Tendsto (fun n => ‖Fn n x‖ₑ ^ r.toReal) atTop (nhds (‖F x‖ₑ ^ r.toReal)) :=
        (ENNReal.continuous_rpow_const.continuousAt.tendsto).comp
          (continuous_enorm.continuousAt.tendsto.comp (hFn_tendsto x))
      refine ht.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hx : x ∈ Metric.closedBall (0 : Point d × ℝ) (n : ℝ) := by
        rw [Metric.mem_closedBall]
        exact hN.trans (Nat.cast_le.mpr hn)
      simp [h, Set.indicator_of_mem hx]
    have hlint_le : ∫⁻ x, ‖F x‖ₑ ^ r.toReal ∂volume ≤ M ^ r.toReal := by
      have h1 : ∫⁻ x, ‖F x‖ₑ ^ r.toReal ∂volume =
          ∫⁻ x, liminf (fun n => h n x) atTop ∂volume := by
        refine lintegral_congr fun x => ?_
        exact (hh_tendsto x).liminf_eq.symm
      rw [h1]
      refine (lintegral_liminf_le hh_meas).trans ?_
      refine Filter.liminf_le_of_frequently_le' (Filter.Frequently.of_forall fun n => ?_)
      have h_eq : ∫⁻ x, h n x ∂volume =
          ∫⁻ x in Metric.closedBall (0 : Point d × ℝ) (n : ℝ), ‖Fn n x‖ₑ ^ r.toReal ∂volume :=
        lintegral_indicator measurableSet_closedBall _
      rw [h_eq]
      have h_norm : eLpNorm (Fn n) r
          (volume.restrict (Metric.closedBall (0 : Point d × ℝ) (n : ℝ))) ≤ M :=
        le_iSup (fun m : ℕ =>
          eLpNorm (Fn m) r (volume.restrict (Metric.closedBall (0 : Point d × ℝ) (m : ℝ)))) n
      have h_pow : (eLpNorm (Fn n) r
          (volume.restrict (Metric.closedBall (0 : Point d × ℝ) (n : ℝ)))) ^ r.toReal ≤
          M ^ r.toReal :=
        ENNReal.rpow_le_rpow h_norm hrpos.le
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hrtop, one_div,
        ENNReal.rpow_inv_rpow hrpos.ne'] at h_pow
      exact h_pow
    calc (∫⁻ x, ‖F x‖ₑ ^ r.toReal ∂volume) ^ (1 / r.toReal)
        ≤ (M ^ r.toReal) ^ (1 / r.toReal) :=
          ENNReal.rpow_le_rpow hlint_le (by positivity)
      _ = M := by
          rw [one_div, ENNReal.rpow_rpow_inv hrpos.ne']

end OMA.P_arxiv_2110_12482_R2_H2_R1_H2

theorem OMA.solution : OMA.R_arxiv_2110_12482_R2_H2_R1.H2 :=
  OMA.P_arxiv_2110_12482_R2_H2_R1_H2.solution_aux
