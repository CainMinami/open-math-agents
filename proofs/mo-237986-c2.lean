import OMAStatements.S_mo_237986_c2
import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal
open OMA.S_mo_237986_c2

namespace Resolvent

/-- the heat kernel -/
noncomputable def G (t u : ℝ) : ℝ := (√(2 * Real.pi * t))⁻¹ * Real.exp (-u ^ 2 / (2 * t))

lemma G_eq {t : ℝ} (ht : 0 < t) (u : ℝ) : gaussianPDFReal 0 t.toNNReal u = G t u := by
  simp [gaussianPDFReal, G, ht.le]

lemma G_nonneg (t u : ℝ) : 0 ≤ G t u := by unfold G; positivity

lemma G_meas : Measurable (fun p : ℝ × ℝ => G p.1 p.2) := by unfold G; fun_prop

lemma G_int {t : ℝ} (ht : 0 < t) : Integrable (G t) := by
  have := integrable_gaussianPDFReal 0 t.toNNReal
  rwa [funext (G_eq ht)] at this

lemma G_total {t : ℝ} (ht : 0 < t) : ∫ u, G t u = 1 := by
  rw [← integral_gaussianPDFReal_eq_one 0 (v := t.toNNReal) (by simpa using ht)]
  exact integral_congr_ae (Eventually.of_forall fun u => (G_eq ht u).symm)

lemma G_second {t : ℝ} (ht : 0 < t) : Integrable (fun u => u ^ 2 * G t u) ∧ ∫ u, u ^ 2 * G t u = t := by
  have hv : t.toNNReal ≠ 0 := by simpa using ht
  have h0 : Integrable (fun u : ℝ => u ^ 2) (gaussianReal 0 t.toNNReal) :=
    (memLp_id_gaussianReal 2).integrable_sq
  have h1 : ∫ u, u ^ 2 ∂(gaussianReal 0 t.toNNReal) = t := by
    have := variance_fun_id_gaussianReal (μ := 0) (v := t.toNNReal)
    rw [variance_of_integral_eq_zero (by fun_prop) (by simp)] at this
    rw [this]; exact Real.coe_toNNReal _ ht.le
  constructor
  · rw [gaussianReal_of_var_ne_zero _ hv, integrable_withDensity_iff (measurable_gaussianPDF _ _)
      (Eventually.of_forall fun _ => gaussianPDF_lt_top)] at h0
    refine h0.congr (Eventually.of_forall fun u => ?_)
    simp only [toReal_gaussianPDF, G_eq ht]
  · rw [integral_gaussianReal_eq_integral_smul hv] at h1
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun u => ?_)) h1
    simp only [G_eq ht, smul_eq_mul]; ring

/-- local domination of the derivative kernel -/
lemma dom {t : ℝ} (ht : 0 < t) (x : ℝ) : ∃ g : ℝ → ℝ, Integrable g ∧
    ∀ x' ∈ Metric.ball x 1, ∀ y, |G t (y - x') * ((y - x') / t)| ≤ g y := by
  refine ⟨fun y => ((√(2 * Real.pi * t))⁻¹ * ((t + 1) / t) * Real.exp (1 / (4 * t))) *
    Real.exp (-(1 / (8 * t)) * (y - x) ^ 2), ?_, ?_⟩
  · exact ((integrable_exp_neg_mul_sq (by positivity)).comp_sub_right x).const_mul _
  · intro x' hx' y
    set w := y - x' with hw
    have hxx : |x' - x| < 1 := by simpa [Real.dist_eq] using hx'
    have h1 : |w| ≤ (t + 1) * Real.exp (w ^ 2 / (4 * t)) := by
      have h2 := Real.add_one_le_exp (w ^ 2 / (4 * t))
      have h3 : |w| ≤ t + w ^ 2 / (4 * t) := by
        rw [← sub_nonneg]
        have : t + w ^ 2 / (4 * t) - |w| = (|w| - 2 * t) ^ 2 / (4 * t) := by
          have e : (|w| - 2 * t) ^ 2 = w ^ 2 - 4 * t * |w| + 4 * t ^ 2 := by rw [← sq_abs w]; ring
          rw [e]; field_simp; ring
        rw [this]; positivity
      have h4 : 0 ≤ w ^ 2 / (4 * t) := by positivity
      nlinarith
    have h2 : w ^ 2 / (4 * t) + -w ^ 2 / (2 * t) ≤ 1 / (4 * t) + -(1 / (8 * t)) * (y - x) ^ 2 := by
      have h3 : (y - x) ^ 2 ≤ 2 * w ^ 2 + 2 := by
        have : y - x = w + (x' - x) := by rw [hw]; ring
        have h5 : (x' - x) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (x' - x)]
        rw [this]; nlinarith [sq_nonneg (w - (x' - x))]
      have h6 : 1 / (4 * t) + -(1 / (8 * t)) * (y - x) ^ 2 - (w ^ 2 / (4 * t) + -w ^ 2 / (2 * t)) =
          (2 * w ^ 2 + 2 - (y - x) ^ 2) / (8 * t) := by field_simp; ring
      have : 0 ≤ (2 * w ^ 2 + 2 - (y - x) ^ 2) / (8 * t) := div_nonneg (by linarith) (by positivity)
      linarith
    rw [abs_mul, abs_of_nonneg (G_nonneg _ _), abs_div, abs_of_pos ht, G]
    calc (√(2 * Real.pi * t))⁻¹ * Real.exp (-w ^ 2 / (2 * t)) * (|w| / t)
        ≤ (√(2 * Real.pi * t))⁻¹ * Real.exp (-w ^ 2 / (2 * t)) *
            (((t + 1) * Real.exp (w ^ 2 / (4 * t))) / t) := by gcongr
      _ = (√(2 * Real.pi * t))⁻¹ * ((t + 1) / t) * Real.exp (w ^ 2 / (4 * t) + -w ^ 2 / (2 * t)) := by
          rw [Real.exp_add]; ring
      _ ≤ (√(2 * Real.pi * t))⁻¹ * ((t + 1) / t) *
            Real.exp (1 / (4 * t) + -(1 / (8 * t)) * (y - x) ^ 2) := by gcongr
      _ = _ := by rw [Real.exp_add]; ring

lemma G_deriv {t : ℝ} (ht : 0 < t) (y x : ℝ) :
    HasDerivAt (fun x => G t (y - x)) (G t (y - x) * ((y - x) / t)) x := by
  unfold G
  have h1 : HasDerivAt (fun x => -(y - x) ^ 2 / (2 * t)) ((y - x) / t) x := by
    refine ((((hasDerivAt_id x).const_sub y).pow 2).neg.div_const (2 * t)).congr_deriv ?_
    norm_num; field_simp
  refine (h1.exp.const_mul (√(2 * Real.pi * t))⁻¹).congr_deriv ?_
  ring

variable {f : ℝ → ℝ} {C : ℝ}

noncomputable def Pt (f : ℝ → ℝ) (t x : ℝ) : ℝ := ∫ y, f y * G t (y - x)
noncomputable def Dt (f : ℝ → ℝ) (t x : ℝ) : ℝ := ∫ y, f y * (G t (y - x) * ((y - x) / t))

lemma meas1 (hf : Measurable f) (t x : ℝ) : AEStronglyMeasurable (fun y => f y * G t (y - x)) volume := by
  unfold G; exact (by fun_prop : Measurable _).aestronglyMeasurable

lemma meas2 (hf : Measurable f) (t x : ℝ) :
    AEStronglyMeasurable (fun y => f y * (G t (y - x) * ((y - x) / t))) volume := by
  unfold G; exact (by fun_prop : Measurable _).aestronglyMeasurable

lemma f_dom (hC : ∀ y, |f y| ≤ C) {t : ℝ} {x : ℝ} {g : ℝ → ℝ}
    (hg : ∀ x' ∈ Metric.ball x 1, ∀ y, |G t (y - x') * ((y - x') / t)| ≤ g y) :
    ∀ x' ∈ Metric.ball x 1, ∀ y, ‖f y * (G t (y - x') * ((y - x') / t))‖ ≤ C * g y := by
  intro x' hx' y
  rw [norm_mul]
  exact mul_le_mul (hC y) (hg x' hx' y) (norm_nonneg _) ((abs_nonneg _).trans (hC y))

lemma Pt_deriv (hf : Measurable f) (hC : ∀ y, |f y| ≤ C) {t : ℝ} (ht : 0 < t) (x : ℝ) :
    HasDerivAt (Pt f t) (Dt f t x) x := by
  obtain ⟨g, hg, hg'⟩ := dom ht x
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun y => C * g y)
    (F := fun x y => f y * G t (y - x)) (F' := fun x y => f y * (G t (y - x) * ((y - x) / t)))
    (Metric.ball_mem_nhds x one_pos) (Eventually.of_forall fun x' => meas1 hf t x') ?_ (meas2 hf t x)
    ?_ (hg.const_mul C) ?_).2
  · refine (((G_int ht).comp_sub_right x).const_mul C).mono' (meas1 hf t x) (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_of_nonneg (G_nonneg _ _)]
    exact mul_le_mul_of_nonneg_right (hC y) (G_nonneg _ _)
  · exact Eventually.of_forall fun y x' hx' => f_dom hC hg' x' hx' y
  · exact Eventually.of_forall fun y x' _ => (G_deriv ht y x').const_mul (f y)

lemma Dt_cont (hf : Measurable f) (hC : ∀ y, |f y| ≤ C) {t : ℝ} (ht : 0 < t) : Continuous (Dt f t) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨g, hg, hg'⟩ := dom ht x
  refine continuousAt_of_dominated (bound := fun y => C * g y)
    (Eventually.of_forall fun x' => meas2 hf t x') ?_ (hg.const_mul C) ?_
  · filter_upwards [Metric.ball_mem_nhds x one_pos] with x' hx'
    exact Eventually.of_forall fun y => f_dom hC hg' x' hx' y
  · refine Eventually.of_forall fun y => Continuous.continuousAt ?_
    unfold G; fun_prop

lemma Pt_bound (hC : ∀ y, |f y| ≤ C) {t : ℝ} (ht : 0 < t) (x : ℝ) : |Pt f t x| ≤ C := by
  have h1 : ∫ y, C * G t (y - x) = C := by
    rw [integral_const_mul, integral_sub_right_eq_self (G t) x, G_total ht, mul_one]
  rw [← h1, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (((G_int ht).comp_sub_right x).const_mul C)
    (Eventually.of_forall fun y => ?_)
  rw [norm_mul, Real.norm_of_nonneg (G_nonneg _ _)]
  exact mul_le_mul_of_nonneg_right (hC y) (G_nonneg _ _)

lemma Dt_bound (hC : ∀ y, |f y| ≤ C) {t : ℝ} (ht : 0 < t) (x : ℝ) : |Dt f t x| ≤ C * (√t)⁻¹ := by
  have hs : 0 < √t := Real.sqrt_pos.2 ht
  have hst : √t * √t = t := Real.mul_self_sqrt ht.le
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  let g : ℝ → ℝ := fun u => C * ((√t)⁻¹ / 2 * G t u + (√t)⁻¹ / (2 * t) * (u ^ 2 * G t u))
  have hg : Integrable g :=
    (((G_int ht).const_mul _).add ((G_second ht).1.const_mul _)).const_mul C
  have h1 : ∫ y, g (y - x) = C * (√t)⁻¹ := by
    rw [integral_sub_right_eq_self g x]
    simp only [g]
    rw [integral_const_mul, integral_add ((G_int ht).const_mul _) ((G_second ht).1.const_mul _),
      integral_const_mul, integral_const_mul, G_total ht, (G_second ht).2]
    field_simp; ring
  rw [← h1, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hg.comp_sub_right x) (Eventually.of_forall fun y => ?_)
  set u := y - x with hu
  rw [norm_mul, norm_mul, Real.norm_of_nonneg (G_nonneg _ _), norm_div, Real.norm_of_nonneg ht.le,
    Real.norm_eq_abs, Real.norm_eq_abs]
  have h2 : |u| / t ≤ (√t)⁻¹ / 2 + (√t)⁻¹ / (2 * t) * u ^ 2 := by
    have : (√t)⁻¹ / 2 + (√t)⁻¹ / (2 * t) * u ^ 2 - |u| / t = (√t)⁻¹ / (2 * t) * (|u| - √t) ^ 2 := by
      have e : (|u| - √t) ^ 2 = u ^ 2 - 2 * √t * |u| + t := by
        rw [sub_sq, sq_abs, Real.sq_sqrt ht.le]; ring
      rw [e]; field_simp; ring
    have h3 : 0 ≤ (√t)⁻¹ / (2 * t) * (|u| - √t) ^ 2 := by positivity
    linarith
  calc |f y| * (G t u * (|u| / t)) ≤ C * (G t u * ((√t)⁻¹ / 2 + (√t)⁻¹ / (2 * t) * u ^ 2)) := by
        have := G_nonneg t u
        have := hC y
        gcongr
    _ = g u := by simp only [g]; ring

lemma half_int {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun t : ℝ => Real.exp (-(c * t)) * (√t)⁻¹) (Set.Ioi 0) ∧
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c * t)) * (√t)⁻¹ = √(Real.pi / c) := by
  have h1 : ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c * t)) * (√t)⁻¹ = √(Real.pi / c) := by
    have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := c) (by norm_num) hc
    rw [Real.Gamma_one_half_eq, ← Real.sqrt_eq_rpow, ← Real.sqrt_mul (by positivity)] at this
    rw [show Real.pi / c = 1 / c * Real.pi by ring, ← this]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : 0 < t := ht
    rw [show (1 / 2 - 1 : ℝ) = -(1 / 2) by norm_num, Real.rpow_neg ht'.le, ← Real.sqrt_eq_rpow]; ring
  refine ⟨?_, h1⟩
  by_contra hc'
  rw [integral_undef hc'] at h1
  exact (Real.sqrt_pos.2 (div_pos Real.pi_pos hc)).ne h1

noncomputable def V (f : ℝ → ℝ) (c m x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c * t)) * Pt f t (x + m * t)
noncomputable def W (f : ℝ → ℝ) (c m x : ℝ) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c * t)) * Dt f t (x + m * t)

lemma Pt_meas (hf : Measurable f) (m x : ℝ) : StronglyMeasurable fun t => Pt f t (x + m * t) := by
  unfold Pt
  refine StronglyMeasurable.integral_prod_right'
    (f := fun p : ℝ × ℝ => f p.2 * G p.1 (p.2 - (x + m * p.1))) ?_
  unfold G; exact (by fun_prop : Measurable _).stronglyMeasurable

lemma Dt_meas (hf : Measurable f) (m x : ℝ) : StronglyMeasurable fun t => Dt f t (x + m * t) := by
  unfold Dt
  refine StronglyMeasurable.integral_prod_right'
    (f := fun p : ℝ × ℝ => f p.2 * (G p.1 (p.2 - (x + m * p.1)) * ((p.2 - (x + m * p.1)) / p.1))) ?_
  unfold G; exact (by fun_prop : Measurable _).stronglyMeasurable

lemma exp_sm (c : ℝ) : StronglyMeasurable fun t : ℝ => Real.exp (-(c * t)) :=
  (by fun_prop : Measurable _).stronglyMeasurable

lemma exp_int {c : ℝ} (hc : 0 < c) : IntegrableOn (fun t : ℝ => Real.exp (-(c * t))) (Set.Ioi 0) := by
  refine (exp_neg_integrableOn_Ioi 0 hc).congr_fun (fun t _ => ?_) measurableSet_Ioi
  simp only [neg_mul]

lemma Dt_dom (hC : ∀ y, |f y| ≤ C) (c m : ℝ) : ∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ x,
    ‖Real.exp (-(c * t)) * Dt f t (x + m * t)‖ ≤ C * (Real.exp (-(c * t)) * (√t)⁻¹) := by
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x
  rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc _ ≤ Real.exp (-(c * t)) * (C * (√t)⁻¹) :=
        mul_le_mul_of_nonneg_left (Dt_bound hC ht _) (Real.exp_pos _).le
    _ = _ := by ring

lemma V_deriv (hf : Measurable f) (hC : ∀ y, |f y| ≤ C) {c : ℝ} (hc : 0 < c) (m x : ℝ) :
    HasDerivAt (V f c m) (W f c m x) x := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun t => C * (Real.exp (-(c * t)) * (√t)⁻¹))
    (F := fun x t => Real.exp (-(c * t)) * Pt f t (x + m * t))
    (F' := fun x t => Real.exp (-(c * t)) * Dt f t (x + m * t))
    (Filter.univ_mem) (Eventually.of_forall fun x' =>
      ((exp_sm c).mul (Pt_meas hf m x')).aestronglyMeasurable) ?_
      ((exp_sm c).mul (Dt_meas hf m x)).aestronglyMeasurable
    ?_ ((half_int hc).1.const_mul C) ?_).2
  · refine ((exp_int hc).const_mul C).mono' ((exp_sm c).mul (Pt_meas hf m x)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
    exact mul_le_mul_of_nonneg_right (Pt_bound hC ht _) (Real.exp_pos _).le
  · filter_upwards [Dt_dom hC c m] with t ht x' _ using ht x'
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht x' _
    have h1 := (Pt_deriv hf hC ht (x' + m * t)).comp_add_const x' (m * t)
    exact h1.const_mul _

lemma W_cont (hf : Measurable f) (hC : ∀ y, |f y| ≤ C) {c : ℝ} (hc : 0 < c) (m : ℝ) :
    Continuous (W f c m) := by
  refine continuous_of_dominated (bound := fun t => C * (Real.exp (-(c * t)) * (√t)⁻¹))
    (fun x => ((exp_sm c).mul (Dt_meas hf m x)).aestronglyMeasurable) ?_ ((half_int hc).1.const_mul C) ?_
  · intro x
    filter_upwards [Dt_dom hC c m] with t ht using ht x
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact continuous_const.mul ((Dt_cont hf hC ht).comp (by fun_prop))

lemma W_bound (hC : ∀ y, |f y| ≤ C) {c : ℝ} (hc : 0 < c) (m x : ℝ) :
    |W f c m x| ≤ C * √(Real.pi / c) := by
  rw [← (half_int hc).2, ← integral_const_mul, ← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le ((half_int hc).1.const_mul C) ?_
  filter_upwards [Dt_dom hC c m] with t ht using ht x

section process
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {B : ℝ≥0 → Ω → ℝ}

lemma value_eq (hB : IsBrownianReal B P) (hBm : Measurable (fun p : ℝ≥0 × Ω => B p.1 p.2))
    (hf : Measurable f) (hC : ∀ y, |f y| ≤ C) {c : ℝ} (hc : 0 < c) (m : ℝ) :
    value P B c m f = V f c m := by
  funext x
  unfold value V
  have hm : Measurable (fun p : Ω × ℝ => Real.exp (-(c * p.2)) * f (x + m * p.2 + B p.2.toNNReal p.1)) := by
    have h1 : Measurable (fun p : Ω × ℝ => B p.2.toNNReal p.1) :=
      hBm.comp ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
    fun_prop
  rw [integral_integral_swap]
  · refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    have ht' : 0 < t := ht
    have hv : t.toNNReal ≠ 0 := by simpa using ht'
    rw [integral_const_mul]
    congr 1
    have h2 := (hB.toIsPreBrownianReal.hasLaw_eval t.toNNReal).integral_comp
      (f := fun z => f (x + m * t + z))
      (hf.comp (measurable_const_add _)).aestronglyMeasurable
    simp only [Function.comp_def] at h2
    rw [h2, integral_gaussianReal_eq_integral_smul hv, Pt,
      ← integral_add_left_eq_self (fun y => f y * G t (y - (x + m * t))) (x + m * t)]
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    simp only [G_eq ht', smul_eq_mul, add_sub_cancel_left]; ring
  · refine Integrable.mono' (g := fun p : Ω × ℝ => C * Real.exp (-(c * p.2))) ?_
      hm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    · exact ((exp_int hc).const_mul C).comp_snd P
    · simp only [Function.uncurry]
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
      exact mul_le_mul_of_nonneg_right (hC _) (Real.exp_pos _).le

end process

/-! ### The step function -/

lemma Dt_step {t : ℝ} (ht : 0 < t) (x : ℝ) : Dt (Set.indicator (Set.Ioi 0) 1) t x = G t x := by
  unfold Dt
  have h1 : (fun y => Set.indicator (Set.Ioi (0 : ℝ)) (1 : ℝ → ℝ) y * (G t (y - x) * ((y - x) / t))) =
      Set.indicator (Set.Ioi 0) (fun y => G t (y - x) * ((y - x) / t)) := by
    funext y; by_cases h : y ∈ Set.Ioi (0 : ℝ)
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  rw [h1, integral_indicator measurableSet_Ioi]
  obtain ⟨g, hg, hg'⟩ := dom ht x
  have h2 := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ)) (f := fun y => -G t (y - x))
    (f' := fun y => G t (y - x) * ((y - x) / t)) (m := 0) ?_ ?_ ?_
  · rw [h2]; simp [G]
  · intro y _
    have h3 := (G_deriv ht (2 * x) (2 * x - (y - x)))
    have h4 : HasDerivAt (fun y => 2 * x - (y - x)) (-1) y := by
      simpa using ((hasDerivAt_id y).sub_const x).const_sub (2 * x)
    have h5 := (HasDerivAt.comp (h₂ := fun x_1 => G t (2 * x - x_1)) y h3 h4).fun_neg
    have e : ∀ z, 2 * x - (2 * x - (z - x)) = z - x := fun z => by ring
    simp only [Function.comp_def, e] at h5
    exact h5.congr_deriv (by ring)
  · refine (hg.mono' ?_ (Eventually.of_forall fun y => hg' x (Metric.mem_ball_self one_pos) y)).integrableOn
    unfold G; exact (by fun_prop : Measurable _).aestronglyMeasurable
  · rw [← neg_zero]
    refine Tendsto.neg ?_
    unfold G
    rw [← mul_zero (√(2 * Real.pi * t))⁻¹]
    refine Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
    have h3 : Tendsto (fun y : ℝ => (y - x) ^ 2) atTop atTop :=
      (tendsto_pow_atTop two_ne_zero).comp (tendsto_atTop_add_const_right _ (-x) tendsto_id)
    have h4 := (h3.atTop_div_const (show 0 < 2 * t by positivity))
    refine (tendsto_neg_atTop_atBot.comp h4).congr fun y => ?_
    simp [neg_div]

lemma W_step (c x : ℝ) : W (Set.indicator (Set.Ioi 0) 1) c 0 x =
    ∫ t in Set.Ioi (0 : ℝ), Real.exp (-(c * t)) * G t x := by
  unfold W
  refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
  rw [Dt_step ht]; simp

lemma G_zero_le {t : ℝ} (ht : 0 < t) (x : ℝ) : G t x ≤ (√t)⁻¹ := by
  unfold G
  have h1 : (√(2 * Real.pi * t))⁻¹ ≤ (√t)⁻¹ := by
    refine inv_anti₀ (Real.sqrt_pos.2 ht) (Real.sqrt_le_sqrt ?_)
    nlinarith [Real.pi_gt_three]
  have h2 : Real.exp (-x ^ 2 / (2 * t)) ≤ 1 := Real.exp_le_one_iff.2 (by
    rw [neg_div]; have : 0 ≤ x ^ 2 / (2 * t) := by positivity
    linarith)
  calc _ ≤ (√t)⁻¹ * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
    _ = _ := mul_one _

lemma step_int {c : ℝ} (hc : 0 < c) (x : ℝ) :
    IntegrableOn (fun t : ℝ => Real.exp (-(c * t)) * G t x) (Set.Ioi 0) := by
  refine (half_int hc).1.mono' ?_ ?_
  · unfold G; exact (by fun_prop : Measurable _).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (G_nonneg _ _)]
    exact mul_le_mul_of_nonneg_left (G_zero_le ht x) (Real.exp_pos _).le

lemma step_gap {c : ℝ} (hc : 0 < c) : ∃ k : ℝ, 0 < k ∧ ∀ x : ℝ, 0 < x → x ≤ 1 →
    k * x ≤ W (Set.indicator (Set.Ioi 0) 1) c 0 0 - W (Set.indicator (Set.Ioi 0) 1) c 0 x := by
  have hk : 0 < 1 - Real.exp (-(1 / 4)) := by
    have := Real.exp_lt_one_iff.2 (show -(1 / 4 : ℝ) < 0 by norm_num); linarith
  refine ⟨Real.exp (-(2 * c)) * ((√(4 * Real.pi))⁻¹ * (1 - Real.exp (-(1 / 4)))), by positivity, ?_⟩
  intro x hx hx1
  rw [W_step, W_step, ← integral_sub (step_int hc 0) (step_int hc x)]
  have hx2 : 0 < x ^ 2 := by positivity
  have hsub : Set.Icc (x ^ 2) (2 * x ^ 2) ⊆ Set.Ioi (0 : ℝ) := fun t ht => lt_of_lt_of_le hx2 ht.1
  have hnn : ∀ t : ℝ, 0 ≤ Real.exp (-(c * t)) * G t 0 - Real.exp (-(c * t)) * G t x ∨ t ≤ 0 := by
    intro t
    by_cases h : t ≤ 0
    · exact Or.inr h
    · left
      have ht : 0 < t := not_le.1 h
      rw [← mul_sub]
      refine mul_nonneg (Real.exp_pos _).le (sub_nonneg.2 ?_)
      unfold G
      gcongr
  have h1 : ∫ t in Set.Icc (x ^ 2) (2 * x ^ 2), (Real.exp (-(c * t)) * G t 0 - Real.exp (-(c * t)) * G t x)
      ≤ ∫ t in Set.Ioi (0 : ℝ), (Real.exp (-(c * t)) * G t 0 - Real.exp (-(c * t)) * G t x) := by
    refine setIntegral_mono_set ((step_int hc 0).sub (step_int hc x)) ?_ (Eventually.of_forall hsub)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hnn t).resolve_right (not_le.2 ht)
  refine le_trans ?_ h1
  have h2 : ∫ t in Set.Icc (x ^ 2) (2 * x ^ 2),
      (Real.exp (-(2 * c)) * ((√(4 * Real.pi))⁻¹ * (1 - Real.exp (-(1 / 4)))) / x) =
      Real.exp (-(2 * c)) * ((√(4 * Real.pi))⁻¹ * (1 - Real.exp (-(1 / 4)))) * x := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
    field_simp; ring
  rw [← h2]
  refine setIntegral_mono_on (by simp) (((step_int hc 0).sub (step_int hc x)).mono_set hsub)
    measurableSet_Icc ?_
  intro t ht
  have ht0 : 0 < t := hsub ht
  have e1 : Real.exp (-(2 * c)) ≤ Real.exp (-(c * t)) := by
    refine Real.exp_le_exp.2 ?_
    have : t ≤ 2 := ht.2.trans (by nlinarith)
    nlinarith
  have e2 : (√(4 * Real.pi))⁻¹ / x ≤ (√(2 * Real.pi * t))⁻¹ := by
    rw [div_eq_mul_inv, ← mul_inv]
    refine inv_anti₀ (Real.sqrt_pos.2 (by positivity)) ?_
    refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [ht.2, Real.pi_pos]
  have e3 : Real.exp (-x ^ 2 / (2 * t)) ≤ Real.exp (-(1 / 4)) := by
    refine Real.exp_le_exp.2 ?_
    rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by norm_num) (by positivity)]
    linarith [ht.2]
  have e4 : G t 0 = (√(2 * Real.pi * t))⁻¹ := by simp [G]
  rw [← mul_sub, e4, G]
  calc Real.exp (-(2 * c)) * ((√(4 * Real.pi))⁻¹ * (1 - Real.exp (-(1 / 4)))) / x
      = Real.exp (-(2 * c)) * ((√(4 * Real.pi))⁻¹ / x * (1 - Real.exp (-(1 / 4)))) := by ring
    _ ≤ Real.exp (-(c * t)) * ((√(2 * Real.pi * t))⁻¹ * (1 - Real.exp (-x ^ 2 / (2 * t)))) := by
        gcongr
    _ = _ := by ring

lemma step_not_diff {c : ℝ} (hc : 0 < c) :
    ¬ DifferentiableAt ℝ (W (Set.indicator (Set.Ioi 0) 1) c 0) 0 := by
  intro h
  set w := W (Set.indicator (Set.Ioi 0) 1) c 0 with hw
  have hev : ∀ x, w (-x) = w x := by
    intro x; rw [hw, W_step, W_step]; simp [G]
  have h1 := h.hasDerivAt
  have h2 : HasDerivAt w (-deriv w 0) 0 := by
    have h3 : HasDerivAt w (deriv w 0) (-0) := by rwa [neg_zero]
    have h9 := (HasDerivAt.comp (h₂ := w) (0 : ℝ) h3 (hasDerivAt_neg (0 : ℝ)))
    simp only [Function.comp_def, hev, mul_neg, mul_one] at h9
    exact h9
  have h4 : deriv w 0 = 0 := by have := h1.unique h2; linarith
  rw [h4] at h1
  obtain ⟨k, hk, hgap⟩ := step_gap hc
  have h5 := (hasDerivAt_iff_isLittleO.1 h1).def (half_pos hk)
  obtain ⟨d, hd, h6⟩ := Metric.eventually_nhds_iff.1 h5
  have h7 := h6 (y := min (d / 2) 1) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    exact (min_le_left _ _).trans_lt (by linarith))
  have hy : 0 < min (d / 2) 1 := by positivity
  have h8 := hgap _ hy (min_le_right _ _)
  rw [← hw] at h8
  simp only [smul_zero, sub_zero, Real.norm_eq_abs, abs_of_pos hy] at h7
  have h9 := (abs_le.1 h7).1
  nlinarith

end Resolvent

open Resolvent in
theorem OMA.solution : type_of% @OMA.S_mo_237986_c2.main := by
  intro Ω _ P _ B hB hBm c hc
  have key : ∀ (m : ℝ) (f : ℝ → ℝ) (C : ℝ), Measurable f → (∀ y, |f y| ≤ C) →
      deriv (value P B c m f) = W f c m := by
    intro m f C hf hC
    rw [value_eq hB hBm hf hC hc m]
    exact funext fun x => (V_deriv hf hC hc m x).deriv
  refine ⟨fun m f C hf hC => ⟨?_, fun x => ?_⟩, ?_⟩
  · rw [contDiff_one_iff_deriv, key m f C hf hC]
    refine ⟨?_, W_cont hf hC hc m⟩
    rw [value_eq hB hBm hf hC hc m]
    exact fun x => (V_deriv hf hC hc m x).differentiableAt
  · rw [key m f C hf hC]; exact W_bound hC hc m x
  · rw [key 0 _ 1 (measurable_one.indicator measurableSet_Ioi) ?_]
    · exact step_not_diff hc
    · intro y
      by_cases h : y ∈ Set.Ioi (0 : ℝ)
      · simp [Set.indicator_of_mem h]
      · simp [Set.indicator_of_notMem h]
