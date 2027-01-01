import OMAStatements.S_mo_277827_c2
import Mathlib

namespace C2_277827
open MeasureTheory Set Filter OMA.S_mo_277827_c2

lemma homog (n : ℕ) (W : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ) (hα : α ≠ 0)
    (hW : ∀ (r : ℝ) (x : EuclideanSpace ℝ (Fin n)), 0 < r → W (r • x) = r ^ α * W x)
    (t : ℝ) (ht : 0 < t) :
    ∫ x, Real.exp (-t * W x) = t ^ (-(n : ℝ) / α) * ∫ x, Real.exp (-W x) := by
  have hr : 0 < t ^ (1 / α) := Real.rpow_pos_of_pos ht _
  have h := Measure.integral_comp_smul_of_nonneg (volume : Measure (EuclideanSpace ℝ (Fin n)))
    (fun x => Real.exp (-W x)) (t ^ (1 / α)) (hR := hr.le)
  have h2 : ∀ x, W (t ^ (1 / α) • x) = t * W x := by
    intro x
    rw [hW _ _ hr, ← Real.rpow_mul ht.le, one_div_mul_cancel hα, Real.rpow_one]
  simp only [h2, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul] at h
  simp only [neg_mul]
  rw [h]
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_neg ht.le]
  congr 1
  ring

lemma intble (t : ℝ) (ht : 0 < t) : Integrable (fun p : ℝ × ℝ => Real.exp (-t * V p)) := by
  have h1 := (integrable_exp_neg_mul_sq ht).mul_prod (integrable_exp_neg_mul_sq ht)
  refine h1.mono' (by unfold V; fun_prop) (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have : 0 ≤ t * (p.1 ^ 2 * p.2 ^ 2) := by positivity
  unfold V
  nlinarith

/-- the one-dimensional integral left after integrating out `y` -/
noncomputable def j (t x : ℝ) : ℝ := Real.exp (-t * x ^ 2) * (Real.sqrt (1 + x ^ 2))⁻¹

lemma fub (t : ℝ) (ht : 0 < t) :
    ∫ p : ℝ × ℝ, Real.exp (-t * V p) = Real.sqrt (Real.pi / t) * ∫ x, j t x := by
  have h := integral_prod (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ)) _ (intble t ht)
  rw [Measure.volume_eq_prod, h, ← integral_const_mul]
  congr 1
  ext x
  have e : ∀ y : ℝ, Real.exp (-t * V (x, y)) =
      Real.exp (-t * x ^ 2) * Real.exp (-(t * (1 + x ^ 2)) * y ^ 2) := by
    intro y
    rw [← Real.exp_add]
    congr 1
    simp only [V]
    ring
  simp only [e]
  rw [integral_const_mul, integral_gaussian, j, ← div_div, Real.sqrt_div (by positivity)]
  ring

lemma jcont (t : ℝ) : Continuous (j t) := by
  unfold j
  have : ∀ x : ℝ, Real.sqrt (1 + x ^ 2) ≠ 0 := fun x => by positivity
  fun_prop (disch := assumption)

lemma jnn (t x : ℝ) : 0 ≤ j t x := by unfold j; positivity

lemma jint (t : ℝ) (ht : 0 < t) : Integrable (j t) := by
  refine (integrable_exp_neg_mul_sq ht).mono' (jcont t).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (jnn t x), j]
  refine mul_le_of_le_one_right (Real.exp_pos _).le ?_
  apply inv_le_one_of_one_le₀
  rw [Real.one_le_sqrt]
  nlinarith [sq_nonneg x]

lemma tail (t R : ℝ) (ht : 0 < t) (hR : 0 < R) (hRt : t * R ^ 2 = 1) :
    ∫ x in Ioi R, j t x ≤ 1 / 2 := by
  have hd : ∀ x ∈ Ici R, HasDerivAt (fun x => -(Real.exp (-t * x ^ 2)) / 2)
      (t * (x * Real.exp (-t * x ^ 2))) x := by
    intro x _
    have := (((hasDerivAt_pow 2 x).const_mul (-t)).exp.neg).div_const 2
    convert! this using 1
    push_cast
    ring
  have hi : IntegrableOn (fun x => t * (x * Real.exp (-t * x ^ 2))) (Ioi R) :=
    ((integrable_mul_exp_neg_mul_sq ht).const_mul t).integrableOn
  have hl : Tendsto (fun x : ℝ => -(Real.exp (-t * x ^ 2)) / 2) atTop (nhds 0) := by
    have h1 : Tendsto (fun x : ℝ => -t * x ^ 2) atTop atBot :=
      (tendsto_pow_atTop (two_ne_zero)).const_mul_atTop_of_neg (by linarith)
    have := ((Real.tendsto_exp_atBot.comp h1).neg).div_const 2
    simpa using this
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hd hi hl
  have hle : ∫ x in Ioi R, j t x ≤ ∫ x in Ioi R, t * (x * Real.exp (-t * x ^ 2)) := by
    refine setIntegral_mono_on (jint t ht).integrableOn hi measurableSet_Ioi fun x hx => ?_
    have hx' : R < x := hx
    have hx0 : 0 < x := hR.trans hx'
    have h1 : (Real.sqrt (1 + x ^ 2))⁻¹ ≤ t * x := by
      rw [inv_le_comm₀ (by positivity) (by positivity)]
      refine le_trans ?_ (Real.le_sqrt_of_sq_le (show x ^ 2 ≤ 1 + x ^ 2 by linarith))
      rw [inv_le_iff_one_le_mul₀ (by positivity), ← hRt]
      have h5 : R ^ 2 ≤ x ^ 2 := by nlinarith
      have h6 := mul_le_mul_of_nonneg_left h5 ht.le
      linarith
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-t * x ^ 2)).le
    unfold j
    linarith
  rw [hval] at hle
  have : Real.exp (-t * R ^ 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    linarith
  linarith

lemma mid (t R : ℝ) (ht : 0 < t) (hR : 0 < R) (hRt : t * R ^ 2 = 1) :
    Real.arsinh R - 1 / 2 ≤ ∫ x in Ioc 0 R, j t x ∧ ∫ x in Ioc 0 R, j t x ≤ Real.arsinh R := by
  have hc : Continuous fun x : ℝ => (Real.sqrt (1 + x ^ 2))⁻¹ := by
    have : ∀ x : ℝ, Real.sqrt (1 + x ^ 2) ≠ 0 := fun x => by positivity
    fun_prop (disch := assumption)
  have hlin : Continuous fun x : ℝ => t * x := by fun_prop
  have h1 : ∫ x in (0 : ℝ)..R, (Real.sqrt (1 + x ^ 2))⁻¹ = Real.arsinh R := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => Real.hasDerivAt_arsinh x)
      (hc.intervalIntegrable _ _)]
    simp
  have h2 : ∫ x in (0 : ℝ)..R, ((Real.sqrt (1 + x ^ 2))⁻¹ - t * x) = Real.arsinh R - 1 / 2 := by
    rw [intervalIntegral.integral_sub (hc.intervalIntegrable _ _)
      (hlin.intervalIntegrable _ _), h1]
    rw [show (∫ x in (0 : ℝ)..R, t * x) = t * ((R ^ 2 - 0 ^ 2) / 2) by
      rw [← integral_id]; exact intervalIntegral.integral_const_mul t _]
    linarith
  rw [← intervalIntegral.integral_of_le hR.le]
  constructor
  · rw [← h2]
    refine intervalIntegral.integral_mono_on hR.le ((hc.sub
      hlin).intervalIntegrable _ _)
      ((jcont t).intervalIntegrable _ _) fun x hx => ?_
    have hx0 : 0 ≤ x := hx.1
    have a1 : 1 - t * x ^ 2 ≤ Real.exp (-t * x ^ 2) := by
      have := Real.add_one_le_exp (-t * x ^ 2)
      linarith
    have a2 : x ≤ Real.sqrt (1 + x ^ 2) := Real.le_sqrt_of_sq_le (by linarith)
    have hs : 0 < Real.sqrt (1 + x ^ 2) := by positivity
    have a3 : x ^ 2 * (Real.sqrt (1 + x ^ 2))⁻¹ ≤ x := by
      rw [← div_eq_mul_inv, div_le_iff₀ hs]
      nlinarith
    have a4 := mul_le_mul_of_nonneg_right a1 (inv_nonneg.mpr hs.le)
    have a5 := mul_le_mul_of_nonneg_left a3 ht.le
    unfold j
    linarith
  · rw [← h1]
    refine intervalIntegral.integral_mono_on hR.le ((jcont t).intervalIntegrable _ _)
      (hc.intervalIntegrable _ _) fun x _ => ?_
    unfold j
    refine mul_le_of_le_one_left (by positivity) ?_
    rw [Real.exp_le_one_iff]
    nlinarith [mul_nonneg ht.le (sq_nonneg x)]

lemma jbound (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) : |(∫ x, j t x) - Real.log (1 / t)| ≤ 4 := by
  set R := Real.sqrt (1 / t) with hRdef
  have hR2 : R ^ 2 = 1 / t := Real.sq_sqrt (by positivity)
  have hR : 0 < R := by positivity
  have hRt : t * R ^ 2 = 1 := by rw [hR2]; field_simp
  have hR1 : 1 ≤ R := by
    rw [hRdef, Real.one_le_sqrt, le_div_iff₀ ht]
    linarith
  have hlog : Real.log (1 / t) = 2 * Real.log R := by
    rw [← hR2, Real.log_pow]
    norm_num
  have habs : ∫ x, j t x = 2 * ∫ x in Ioi 0, j t x := by
    rw [← integral_comp_abs]
    congr 1
    ext x
    simp [j]
  have hsplit : ∫ x in Ioi 0, j t x = (∫ x in Ioc 0 R, j t x) + ∫ x in Ioi R, j t x := by
    rw [← Ioc_union_Ioi_eq_Ioi hR.le, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (jint t ht).integrableOn (jint t ht).integrableOn]
  have ht0 : 0 ≤ ∫ x in Ioi R, j t x := integral_nonneg fun x => jnn t x
  have ht2 := tail t R ht hR hRt
  obtain ⟨m1, m2⟩ := mid t R ht hR hRt
  have hs : Real.sqrt (1 + R ^ 2) ≤ 2 * R := Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩
  have l1 : Real.log R ≤ Real.arsinh R :=
    Real.log_le_log hR (by linarith [Real.sqrt_nonneg (1 + R ^ 2)])
  have l2 : Real.arsinh R ≤ Real.log 3 + Real.log R := by
    rw [← Real.log_mul (by norm_num) hR.ne']
    exact Real.log_le_log (by positivity) (by linarith)
  have l3 : Real.log 3 ≤ 3 / 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num), show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.exp_add]
    have := Real.exp_one_gt_d9
    have := Real.add_one_le_exp (1 / 2 : ℝ)
    nlinarith
  rw [habs, hsplit, hlog, abs_le]
  constructor <;> linarith

end C2_277827

open C2_277827 in
theorem OMA.solution : type_of% @OMA.S_mo_277827_c2.main := by
  refine ⟨homog, intble, fun t ht ht1 => ?_⟩
  rw [fub t ht, ← mul_sub, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_comm]
  exact mul_le_mul_of_nonneg_right (jbound t ht ht1) (Real.sqrt_nonneg _)
