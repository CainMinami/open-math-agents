import OMAStatements.S_mo_77514_c2
import Mathlib

namespace Y6_77514
open OMA.S_mo_77514_c2 Set MeasureTheory

lemma op_tri (a x : ℝ) (hx : x ∈ Icc 0 a) (f : ℝ → ℝ) : op (triangle a) f x = ∫ y in (0:ℝ)..(a - x), f y := by
  rw [intervalIntegral.integral_of_le (by linarith [hx.2]), ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc, op]
  congr 1; ext y
  have : ((x, y) ∈ triangle a) ↔ y ∈ Icc 0 (a - x) := by
    simp only [triangle, mem_ofPred_eq, mem_Icc]
    exact ⟨fun h => ⟨h.2.1, by linarith [h.2.2]⟩, fun h => ⟨hx.1, h.1, by linarith [h.2]⟩⟩
  by_cases h : y ∈ Icc 0 (a - x)
  · rw [indicator_of_mem h, indicator_of_mem (this.2 h), one_mul]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt this.1 h), zero_mul]

lemma op_low (a x : ℝ) (hx : x ∈ Icc 0 a) (f : ℝ → ℝ) : op (lowerTriangle a) f x = ∫ y in (0:ℝ)..x, f y := by
  rw [intervalIntegral.integral_of_le hx.1, ← integral_Icc_eq_integral_Ioc,
    ← integral_indicator measurableSet_Icc, op]
  congr 1; ext y
  have : ((x, y) ∈ lowerTriangle a) ↔ y ∈ Icc 0 x := by
    simp only [lowerTriangle, mem_ofPred_eq, mem_Icc]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hx.2⟩⟩
  by_cases h : y ∈ Icc 0 x
  · rw [indicator_of_mem h, indicator_of_mem (this.2 h), one_mul]
  · rw [indicator_of_notMem h, indicator_of_notMem (mt this.1 h), zero_mul]

/-- A continuous extension and its primitive. -/
lemma ext_prim (a : ℝ) (ha : 0 < a) (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 a)) :
    ∃ Φ : ℝ → ℝ, Φ 0 = 0 ∧ (∀ x ∈ Icc 0 a, HasDerivAt Φ (f x) x) ∧ ∀ x ∈ Icc 0 a, ∫ y in (0:ℝ)..x, f y = Φ x := by
  let F : ℝ → ℝ := IccExtend ha.le ((Icc 0 a).domRestrict f)
  have hF : Continuous F := hf.domRestrict.Icc_extend'
  have e : ∀ x ∈ Icc 0 a, F x = f x := fun x hx => by
    simp only [F]; rw [IccExtend_of_mem ha.le _ hx]; rfl
  refine ⟨fun x => ∫ y in (0:ℝ)..x, F y, by simp, fun x hx => ?_, fun x hx => ?_⟩
  · rw [← e x hx]; exact hF.integral_hasStrictDerivAt 0 x |>.hasDerivAt
  · refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hx.1] at hy
    exact (e y ⟨hy.1, hy.2.trans hx.2⟩).symm

lemma zero_prim (a : ℝ) (ha : 0 < a) (f Φ : ℝ → ℝ) (h : ∀ x ∈ Icc 0 a, HasDerivAt Φ (f x) x)
    (h0 : ∀ x ∈ Icc 0 a, Φ x = 0) : ∀ x ∈ Icc 0 a, f x = 0 := fun x hx =>
  (uniqueDiffOn_Icc ha x hx).eq_deriv _ (h x hx).hasDerivWithinAt
    ((hasDerivWithinAt_const x (Icc 0 a) (0:ℝ)).congr h0 (h0 x hx))

lemma const (a : ℝ) (P : ℝ → ℝ) (h : ∀ x ∈ Icc 0 a, HasDerivAt P 0 x) : ∀ x ∈ Icc 0 a, P x = P 0 :=
  constant_of_has_deriv_right_zero (fun x hx => (h x hx).continuousAt.continuousWithinAt)
    fun x hx => (h x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt

lemma low (a : ℝ) (ha : 0 < a) (c : ℝ) : ¬ IsEigenvalue (lowerTriangle a) a c := by
  rintro ⟨f, hf, ⟨z, hz, hfz⟩, h⟩
  obtain ⟨Φ, h0, hd, hi⟩ := ext_prim a ha f hf
  have h' : ∀ x ∈ Icc 0 a, Φ x = c * f x := fun x hx => by rw [← h x hx, op_low a x hx, hi x hx]
  refine hfz (zero_prim a ha f Φ hd (fun x hx => ?_) z hz)
  by_cases hc : c = 0
  · rw [h' x hx, hc, zero_mul]
  · have := const a (fun x => Φ x * Real.exp (-(x / c))) (fun x hx => by
      have e := (hd x hx).mul (((hasDerivAt_id x).div_const c).neg.exp)
      refine e.congr_deriv ?_
      simp only [id]
      rw [h' x hx]; field_simp; ring) x hx
    simp only [h0, zero_mul] at this
    exact (mul_eq_zero.1 this).resolve_right (Real.exp_ne_zero _)

lemma tri (a : ℝ) (ha : 0 < a) (c : ℝ) (H : IsEigenvalue (triangle a) a c) :
    ∃ k : ℤ, c = 2 * a / (Real.pi * (4 * k + 1)) := by
  obtain ⟨f, hf, ⟨z, hz, hfz⟩, h⟩ := H
  obtain ⟨Φ, h0, hd, hi⟩ := ext_prim a ha f hf
  have hm : ∀ x ∈ Icc 0 a, a - x ∈ Icc 0 a := fun x hx => ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h' : ∀ x ∈ Icc 0 a, Φ (a - x) = c * f x := fun x hx => by rw [← h x hx, op_tri a x hx, hi _ (hm x hx)]
  have h'' : ∀ x ∈ Icc 0 a, Φ x = c * f (a - x) := fun x hx => by
    rw [← h' _ (hm x hx)]; congr 1; ring
  have hc : c ≠ 0 := by
    rintro rfl
    exact hfz (zero_prim a ha f Φ hd (fun x hx => by rw [h'' x hx, zero_mul]) z hz)
  have hd2 : ∀ x ∈ Icc 0 a, HasDerivAt (fun x => Φ (a - x)) (-f (a - x)) x := fun x hx => by
    have := (hd _ (hm x hx)).comp x ((hasDerivAt_id x).const_sub a)
    refine this.congr_deriv ?_; simp
  have hcos : ∀ x : ℝ, HasDerivAt (fun x => Real.cos (x / c)) (-Real.sin (x / c) * (1 / c)) x := fun x =>
    ((hasDerivAt_id x).div_const c).cos
  have hsin : ∀ x : ℝ, HasDerivAt (fun x => Real.sin (x / c)) (Real.cos (x / c) * (1 / c)) x := fun x =>
    ((hasDerivAt_id x).div_const c).sin
  have hP := const a (fun x => Φ (a - x) * Real.cos (x / c) + Φ x * Real.sin (x / c)) (fun x hx => by
    refine (((hd2 x hx).mul (hcos x)).add ((hd x hx).mul (hsin x))).congr_deriv ?_
    rw [h' x hx, h'' x hx]; field_simp; ring)
  have hQ := const a (fun x => Φ x * Real.cos (x / c) - Φ (a - x) * Real.sin (x / c)) (fun x hx => by
    refine (((hd x hx).mul (hcos x)).sub ((hd2 x hx).mul (hsin x))).congr_deriv ?_
    rw [h' x hx, h'' x hx]; field_simp; ring)
  simp only [h0, sub_zero, zero_div, Real.cos_zero, Real.sin_zero, mul_one, mul_zero, add_zero] at hP hQ
  have hne : Φ a ≠ 0 := by
    intro hz0
    refine hfz ((mul_eq_zero.1 ((h' z hz).symm.trans ?_)).resolve_left hc)
    have p := hP z hz
    have q := hQ z hz
    rw [hz0] at p
    linear_combination Real.cos (z / c) * p - Real.sin (z / c) * q - Φ (a - z) * Real.sin_sq_add_cos_sq (z / c)
  have hs : Real.sin (a / c) = 1 := by
    have p := hP a ⟨ha.le, le_rfl⟩
    rw [sub_self, h0, zero_mul, zero_add] at p
    exact mul_left_cancel₀ hne (by rw [p, mul_one])
  obtain ⟨k, hk⟩ := Real.sin_eq_one_iff.1 hs
  refine ⟨k, ?_⟩
  have e : a / c = Real.pi * (4 * k + 1) / 2 := by rw [← hk]; ring
  have hn : Real.pi * (4 * k + 1) ≠ 0 := by
    intro h0; rw [h0, zero_div] at e; exact (div_ne_zero ha.ne' hc) e
  rw [div_eq_div_iff hc two_ne_zero] at e
  rw [eq_div_iff hn]; linarith

lemma tri_conv (a : ℝ) (ha : 0 < a) (k : ℤ) : IsEigenvalue (triangle a) a (2 * a / (Real.pi * (4 * k + 1))) := by
  have hk : (4 * k + 1 : ℝ) ≠ 0 := by exact_mod_cast (by omega : 4 * k + 1 ≠ 0)
  set w : ℝ := Real.pi * (4 * k + 1) / (2 * a) with hw
  have hw0 : w ≠ 0 := div_ne_zero (mul_ne_zero Real.pi_ne_zero hk) (by positivity)
  have hc : 2 * a / (Real.pi * (4 * k + 1)) = w⁻¹ := by rw [hw, inv_div]
  refine ⟨fun x => Real.cos (w * x), by fun_prop, ⟨0, ⟨le_rfl, ha.le⟩, by simp⟩, fun x hx => ?_⟩
  rw [op_tri a x hx, hc, intervalIntegral.integral_comp_mul_left _ hw0, integral_cos]
  have : w * (a - x) = Real.pi / 2 - w * x + k * (2 * Real.pi) := by
    rw [hw]; field_simp; ring
  rw [this, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two_sub]
  simp

end Y6_77514

theorem OMA.solution : type_of% @OMA.S_mo_77514_c2.main := fun a ha =>
  ⟨fun c => ⟨Y6_77514.tri a ha c, fun ⟨k, hk⟩ => hk ▸ Y6_77514.tri_conv a ha k⟩, Y6_77514.low a ha⟩
