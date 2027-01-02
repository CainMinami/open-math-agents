import OMAStatements.S_mo_204422_c2

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal Real

noncomputable section
namespace WienerEstimate

/-- A common estimate for the probability measure and the angle interval.
The integral identity only needs to be proved when the energy is finite. -/
private lemma square_bound {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] (hm : ν.real univ ≤ 2)
    {f : α → ℝ} (hf : Measurable f) {a : ℝ}
    (ha : Integrable f ν → (∫ x, f x ∂ν) = a) :
    ENNReal.ofReal (a ^ 2) ≤ 2 * ∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂ν := by
  have hn : 0 ≤ᵐ[ν] fun x => f x ^ 2 := ae_of_all _ fun x => sq_nonneg _
  by_cases h : (∫⁻ x, ENNReal.ofReal (f x ^ 2) ∂ν) = ∞
  · simp [h]
  have hi : Integrable (fun x => f x ^ 2) ν :=
    ⟨(hf.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal hn).2 (lt_top_iff_ne_top.mpr h)⟩
  have hi' := ((memLp_two_iff_integrable_sq hf.aestronglyMeasurable).2 hi).integrable
    (by norm_num)
  have hb : (∫ x, (4 * a) * f x ∂ν) ≤ ∫ x, 4 * f x ^ 2 + a ^ 2 ∂ν := by
    apply integral_mono (hi'.const_mul _) ((hi.const_mul _).add (integrable_const _))
    intro x
    dsimp
    nlinarith [sq_nonneg (2 * f x - a)]
  rw [integral_const_mul, ha hi', integral_add (hi.const_mul _) (integrable_const _),
    integral_const_mul, integral_const, smul_eq_mul] at hb
  rw [← ofReal_integral_eq_lintegral_ofReal hi hn, ← show ENNReal.ofReal 2 = 2 by norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [mul_le_mul_of_nonneg_right hm (sq_nonneg a)]

private lemma centered {E : Type*} [MeasurableSpace E] {μ : Measure E}
    [IsProbabilityMeasure μ] {g : E → ℝ} (hg : Measurable g)
    (hi : Integrable g μ) (hz : (∫ x, g x ∂μ) = 0) :
    (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂μ) ≤
      2 * ∫⁻ p, ENNReal.ofReal ((g p.2 - g p.1) ^ 2) ∂μ.prod μ := by
  rw [lintegral_prod _ (by fun_prop), ← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro x
  dsimp
  rw [← neg_sq (g x)]
  apply square_bound (ν := μ) (by norm_num [Measure.real])
    (f := fun y => g y - g x) (hg.sub measurable_const)
  intro _
  rw [integral_sub hi (integrable_const _), hz, integral_const]
  simp

private def angles : Measure ℝ := volume.restrict (Ioc 0 (π / 2))

private instance : IsFiniteMeasure angles := by
  unfold angles
  infer_instance

private lemma angles_mass : angles.real univ ≤ 2 := by
  rw [Measure.real, angles, Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero,
    ENNReal.toReal_ofReal (by positivity)]
  linarith [Real.pi_lt_four]

variable {E B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup B] [NormedSpace ℝ B]

open ContinuousLinearMap (rotation)

/-- Along a quarter circle the velocity is the second coordinate of the rotation. -/
private lemma arc_bound (L : E →L[ℝ] B) {F : B → ℝ} (hF : Differentiable ℝ F)
    (p : E × E) :
    ENNReal.ofReal ((F (L p.2) - F (L p.1)) ^ 2) ≤
    2 * ∫⁻ t, ENNReal.ofReal (‖fderiv ℝ F (L (rotation t p).1)‖ ^ 2) *
      ENNReal.ofReal (‖L (rotation t p).2‖ ^ 2) ∂angles := by
  let c := fun t : ℝ => (rotation t p).1
  let g := fun t : ℝ => F (L (c t))
  have hd (t : ℝ) : HasDerivAt g
      (fderiv ℝ F (L (c t)) (L (rotation t p).2)) t := by
    have hc : HasDerivAt c (rotation t p).2 t :=
      ((Real.hasDerivAt_cos t).smul_const p.1).add
        ((Real.hasDerivAt_sin t).smul_const p.2)
    exact ((hF (L (c t))).hasFDerivAt.comp (c t) L.hasFDerivAt).comp_hasDerivAt t hc
  refine (square_bound angles_mass (measurable_deriv g) ?_).trans ?_
  · intro hi
    have hp : 0 ≤ π / 2 := by positivity
    have ht : IntervalIntegrable (deriv g) volume 0 (π / 2) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hp).2 hi
    have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := g) (fun t _ => (hd t).differentiableAt.hasDerivAt) ht
    rw [intervalIntegral.integral_of_le hp] at he
    simpa [angles, g, c, ContinuousLinearMap.rotation_apply] using he
  · refine mul_le_mul_of_nonneg_left (lintegral_mono ?_) (by positivity)
    intro t
    dsimp only
    rw [(hd t).deriv, ← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
    apply ENNReal.ofReal_le_ofReal
    rw [← sq_abs, ← Real.norm_eq_abs]
    exact pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.le_opNorm _ _) 2

variable [MeasurableSpace E] [BorelSpace E] [CompleteSpace E] [SecondCountableTopology E]
  {μ : Measure E} [IsGaussian μ]

private lemma rotate_integral (hz : (∫ x, x ∂μ) = 0)
    {u v : E → ℝ≥0∞} (hu : Measurable u) (hv : Measurable v) :
    (∫⁻ p, ∫⁻ t, u (rotation t p).1 * v (rotation t p).2 ∂angles ∂μ.prod μ) =
      ((∫⁻ x, u x ∂μ) * ∫⁻ y, v y ∂μ) * angles univ := by
  have hc : Continuous (fun z : (E × E) × ℝ => rotation z.2 z.1) := by
    simp only [ContinuousLinearMap.rotation_apply]
    fun_prop
  have h (t : ℝ) :
      (∫⁻ p, u (rotation t p).1 * v (rotation t p).2 ∂μ.prod μ) =
      ((∫⁻ x, u x ∂μ) * ∫⁻ y, v y ∂μ) := by
    have hm : Measurable (fun p : E × E => u p.1 * v p.2) := by fun_prop
    have he := lintegral_map (μ := μ.prod μ) hm
      (rotation (E := E) t).continuous.measurable
    rw [IsGaussian.map_rotation_eq_self (μ := μ) hz t] at he
    exact he.symm.trans (lintegral_prod_mul hu.aemeasurable hv.aemeasurable)
  rw [lintegral_lintegral_swap]
  · simp only [h, lintegral_const]
  · exact ((hu.comp hc.measurable.fst).mul (hv.comp hc.measurable.snd)).aemeasurable

/-- The argument works for any continuous linear observation of a centered
Gaussian random variable, in particular the inclusion of paths into L². -/
private theorem gaussian_bound [MeasurableSpace B] [BorelSpace B]
    (hz : (∫ x, x ∂μ) = 0) (L : E →L[ℝ] B) :
    ∃ C : ℝ≥0∞, 0 < C ∧ C < ∞ ∧
      ∀ F : B → ℝ, Differentiable ℝ F →
        Integrable (fun x => F (L x)) μ →
        (∫ x, F (L x) ∂μ) = 0 →
        (∫⁻ x, ENNReal.ofReal (F (L x) ^ 2) ∂μ) ≤
          C * ∫⁻ x, ENNReal.ofReal (‖fderiv ℝ F (L x)‖ ^ 2) ∂μ := by
  let v := fun x => ENNReal.ofReal (‖L x‖ ^ 2)
  have hv : Measurable v := (L.continuous.measurable.norm.pow_const 2).ennreal_ofReal
  have hL : MemLp (fun x => L x) 2 μ :=
    (IsGaussian.memLp_two_id (μ := μ)).continuousLinearMap_comp L
  have hfin : (∫⁻ x, v x ∂μ) < ∞ :=
    (hasFiniteIntegral_iff_ofReal (f := fun x => ‖L x‖ ^ 2)
      (ae_of_all _ fun x => sq_nonneg _)).1
      ((memLp_two_iff_integrable_sq_norm hL.1).1 hL).2
  let K := 2 * (2 * ((∫⁻ x, v x ∂μ) * angles univ))
  refine ⟨K + 1, by positivity, ?_, ?_⟩
  · unfold K
    exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by finiteness)
      (ENNReal.mul_lt_top (by finiteness)
        (ENNReal.mul_lt_top hfin (measure_lt_top _ _))), by finiteness⟩
  intro F hF hi hzero
  let u := fun x => ENNReal.ofReal (‖fderiv ℝ F (L x)‖ ^ 2)
  have hu : Measurable u :=
    (((measurable_fderiv ℝ F).comp L.continuous.measurable).norm.pow_const 2).ennreal_ofReal
  have hg : Measurable (fun x => F (L x)) := (hF.continuous.comp L.continuous).measurable
  refine (centered hg hi hzero).trans ?_
  calc
    _ ≤ 2 * ∫⁻ p, 2 * (∫⁻ t, u (rotation t p).1 * v (rotation t p).2 ∂angles) ∂μ.prod μ :=
      mul_le_mul_of_nonneg_left (lintegral_mono (arc_bound L hF)) (by positivity)
    _ = K * (∫⁻ x, u x ∂μ) := by
      rw [lintegral_const_mul' _ _ (by finiteness), rotate_integral hz hu hv]
      unfold K
      ac_rfl
    _ ≤ (K + 1) * (∫⁻ x, u x ∂μ) :=
      mul_le_mul_of_nonneg_right le_self_add (by positivity)

end WienerEstimate

open OMA.S_mo_204422_c2

theorem OMA.solution : type_of% @OMA.S_mo_204422_c2.main := by
  intro μ hμ hz _ _
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  exact WienerEstimate.gaussian_bound (μ := μ) hz pathL2

