import OMAStatements.S_mo_155566_c2
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace OMA.S_mo_155566_c2

local instance : IsProbabilityMeasure normal := by unfold normal; infer_instance
local instance : IsProbabilityMeasure planar := by unfold planar; infer_instance

private lemma even_mass (g : ℝ → ℝ≥0∞) (h : ∀ z, g (-z) = g z) :
    2 * (∫⁻ z in Ici (0 : ℝ), g z) = ∫⁻ z, g z := by
  have e : (∫⁻ z in Iic (0 : ℝ), g z) = ∫⁻ z in Ici (0 : ℝ), g z := by
    rw [← lintegral_indicator measurableSet_Iic, ← lintegral_indicator measurableSet_Ici,
      ← lintegral_neg_eq_self (μ := volume) ((Iic (0 : ℝ)).indicator g)]
    simp [Set.indicator, h]
  rw [two_mul, ← lintegral_add_compl (μ := volume) g (measurableSet_Ici (a := (0 : ℝ))),
    compl_Ici, Measure.restrict_congr_set Iio_ae_eq_Iic, e]

private lemma axial_free (s : ℝ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z : ℝ, ∫⁻ b, g (z + s * b) ∂normal) = ∫⁻ z, g z := by
  rw [lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)]
  simp_rw [lintegral_add_right_eq_self g]
  simp

private lemma axial_fold (s : ℝ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z in Ici (0 : ℝ), ∫⁻ b, g |z + s * b| ∂normal) =
      ∫⁻ z in Ici (0 : ℝ), g z := by
  have symm : normal.map (fun b => -b) = normal := by
    unfold normal
    rw [gaussianReal_map_neg, neg_zero]
  apply (ENNReal.mul_right_inj (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp)).mp
  rw [even_mass _ (by
    intro z
    rw [← symm, lintegral_map (by fun_prop) (by fun_prop), symm]
    simp only [mul_neg, ← neg_add, abs_neg])]
  rw [axial_free s (fun a => g |a|) (by fun_prop),
    ← even_mass (fun a => g |a|) (by simp)]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ici] with z hz
  rw [abs_of_nonneg (mem_Ici.mp hz)]

private lemma axial (m : Bool) (s : ℝ) (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ z in (if m then Ici (0 : ℝ) else univ),
      ∫⁻ b, (Ici (0 : ℝ)).indicator g
        (if m then |z + s * b| else z + s * b) ∂normal) =
      ∫⁻ z in Ici (0 : ℝ), g z := by
  cases m
  · simp only [Bool.false_eq_true, ↓reduceIte, Measure.restrict_univ]
    rw [axial_free s _ (hg.indicator measurableSet_Ici), lintegral_indicator measurableSet_Ici]
  · simp only [↓reduceIte, Set.indicator_of_mem (mem_Ici.mpr (abs_nonneg _))]
    exact axial_fold s g hg

private lemma mdisk (R : ℝ) : Measurable (disk R) :=
  measurable_const.indicator (measurableSet_le (by fun_prop) measurable_const)

private lemma transverse (R s : ℝ) (F : Plane → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ w : Plane, ∫⁻ x : Plane, disk R x * F (x + s • w) ∂volume ∂planar) =
      ∫⁻ y : Plane, (∫⁻ w : Plane, disk R (y - s • w) ∂planar) * F y := by
  have hd := mdisk R
  have shift (w : Plane) :
      (∫⁻ x : Plane, disk R x * F (x + s • w)) =
        ∫⁻ y : Plane, disk R (y - s • w) * F y := by
    simpa only [add_sub_cancel_right] using
      lintegral_add_right_eq_self (μ := volume) (fun y => disk R (y - s • w) * F y) (s • w)
  simp_rw [shift]
  rw [lintegral_lintegral_swap (by unfold Function.uncurry; fun_prop)]
  exact lintegral_congr fun y => lintegral_mul_const _ (by fun_prop)

private lemma bound (J L D R : ℝ) (hJ : 0 < J) (hL : 0 < L) (y : Plane) :
    profile J L D R y ≤ ENNReal.ofReal (J / L) := by
  calc
    _ ≤ ∫⁻ t in Ioi (0 : ℝ), rate J L t := by
      apply lintegral_mono
      intro t
      apply mul_le_of_le_one_right'
      calc
        _ ≤ ∫⁻ _w : Plane, (1 : ℝ≥0∞) ∂planar := by
          apply lintegral_mono
          intro w
          simp [disk, Set.indicator]
          split <;> simp
        _ = 1 := by simp
    _ = _ := by
      unfold rate
      rw [← ofReal_integral_eq_lintegral_ofReal
        ((exp_neg_integrableOn_Ioi 0 hL).integrable.const_mul J)
        (Filter.Eventually.of_forall (fun x => mul_nonneg hJ.le (Real.exp_pos _).le)),
        integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hL)]
      simp [div_eq_mul_inv]


private lemma ages (J L D R : ℝ) (F : Plane → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ t in Ioi (0 : ℝ), rate J L t * ∫⁻ y : Plane,
      (∫⁻ w : Plane, disk R (y - scale D t • w) ∂planar) * F y) =
    ∫⁻ y : Plane, profile J L D R y * F y := by
  have hd := mdisk R
  have hs : Measurable (scale D) := by unfold scale; fun_prop
  have hr : Measurable (rate J L) := by unfold rate; fun_prop
  have hm : Measurable (fun p : ℝ × Plane =>
      ∫⁻ w : Plane, disk R (p.2 - scale D p.1 • w) ∂planar) := by
    apply Measurable.lintegral_prod_right
    unfold Function.uncurry
    fun_prop
  have he (t : ℝ) : rate J L t * (∫⁻ y : Plane,
      (∫⁻ w : Plane, disk R (y - scale D t • w) ∂planar) * F y) =
      ∫⁻ y : Plane, (rate J L t *
        (∫⁻ w : Plane, disk R (y - scale D t • w) ∂planar)) * F y := by
    simp_rw [mul_assoc]
    exact (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
  simp_rw [he]
  rw [lintegral_lintegral_swap (by
    exact ((hr.comp measurable_fst).mul hm |>.mul (hF.comp measurable_snd)).aemeasurable)]
  apply lintegral_congr
  intro y
  exact lintegral_mul_const _ (hr.mul (hm.comp (measurable_id.prodMk measurable_const)))

private lemma integrand_meas (J L D R : ℝ) :
    Measurable (fun p : Plane × ℝ => rate J L p.2 *
      ∫⁻ w : Plane, disk R (p.1 - scale D p.2 • w) ∂planar) := by
  have hd := mdisk R
  have hs : Measurable (scale D) := by unfold scale; fun_prop
  have hr : Measurable (rate J L) := by unfold rate; fun_prop
  apply (hr.comp measurable_snd).mul
  apply Measurable.lintegral_prod_right
  unfold Function.uncurry
  fun_prop

private lemma positive (J L D R : ℝ) (hJ : 0 < J) (hD : 0 < D) (hR : 0 < R)
    (y : Plane) : 0 < profile J L D R y := by
  have hd := mdisk R
  unfold profile
  apply (lintegral_pos_iff_support
    ((integrand_meas J L D R).comp (measurable_const (a := y) |>.prodMk measurable_id))).mpr
  have ht : 0 < (volume.restrict (Ioi (0 : ℝ))) (Ioi 0) := by
    rw [Measure.restrict_apply measurableSet_Ioi, inter_self]
    exact isOpen_Ioi.measure_pos _ ⟨1, mem_Ioi.mpr zero_lt_one⟩
  refine ht.trans_le (measure_mono ?_)
  intro t ht'
  have ht0 : 0 < t := ht'
  change rate J L t * (∫⁻ w : Plane, disk R (y - scale D t • w) ∂planar) ≠ 0
  refine mul_ne_zero (ENNReal.ofReal_pos.mpr (mul_pos hJ (Real.exp_pos _))).ne' ?_
  apply ne_of_gt
  apply (lintegral_pos_iff_support (by fun_prop)).mpr
  let U := {w : Plane | (y - scale D t • w).1 ^ 2 + (y - scale D t • w).2 ^ 2 < R ^ 2}
  have ho : IsOpen U := isOpen_lt (by fun_prop) continuous_const
  have hs : scale D t ≠ 0 := by unfold scale; positivity
  have hn : U.Nonempty := by
    refine ⟨(scale D t)⁻¹ • y, ?_⟩
    simp only [U, mem_ofPred_eq, smul_inv_smul₀ hs, sub_self, Prod.fst_zero, Prod.snd_zero]
    simpa using pow_pos hR 2
  have ha : (volume : Measure ℝ) ≪ normal := gaussianReal_absolutelyContinuous' 0 one_ne_zero
  have hp : (volume : Measure Plane) ≪ planar := ha.prod ha
  have hu : 0 < planar U := pos_of_ne_zero (fun h => (ho.measure_pos volume hn).ne' (hp h))
  refine hu.trans_le (measure_mono ?_)
  intro w hw
  change disk R (y - scale D t • w) ≠ 0
  change (y - scale D t • w).1 ^ 2 + (y - scale D t • w).2 ^ 2 < R ^ 2 at hw
  simp only [disk, Set.indicator, mem_ofPred_eq, if_pos hw.le, ne_eq, one_ne_zero, not_false_eq_true]

end OMA.S_mo_155566_c2

open OMA.S_mo_155566_c2

theorem OMA.solution : type_of% @OMA.S_mo_155566_c2.main := by
  intro J L D R hJ hL hD hR
  refine ⟨?_, Measurable.lintegral_prod_right (integrand_meas J L D R),
    fun y => ⟨positive J L D R hJ hD hR y, bound J L D R hJ hL y⟩, fun d _ => hasDerivAt_const _ _⟩
  intro f hf m
  let F := fun y : Plane => ∫⁻ z in Ici (0 : ℝ), f (y,z)
  have hF : Measurable F := Measurable.lintegral_prod_right hf
  rw [← ages J L D R F hF]
  unfold count
  apply lintegral_congr
  intro t
  rw [← transverse R (scale D t) F hF]
  congr 1
  apply lintegral_congr
  intro w
  apply lintegral_congr
  intro x
  congr 1
  exact axial m (scale D t) (fun q => f (x + scale D t • w, q)) (by fun_prop)
