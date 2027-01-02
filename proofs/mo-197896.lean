import OMAStatements.S_mo_197896
import Mathlib

namespace OMA.P197896
open MeasureTheory Set Filter OMA.S_mo_197896
open scoped Topology Interval

noncomputable def cc (k : ℕ) : ℝ := ((k:ℝ)+1)*((k:ℝ)+2)

noncomputable def Q (k : ℕ) (u : ℝ) : ℝ := if k = 0 then Real.log u else -((u^k)⁻¹)/k

noncomputable def al (k : ℕ) (u : ℝ) : ℝ :=
  cc k * u^(2*k+1) * ((1-u)*(u+((k:ℝ)+2)*(1-u)))

noncomputable def be (k : ℕ) (u : ℝ) : ℝ :=
  cc k * (if k = 0 then -(u * Real.log u) else (u^(k+1) - u^(2*k+1))/k)

noncomputable def P (k : ℕ) (u : ℝ) : ℝ := ((k:ℝ)+1) * (((k:ℝ)+2)*u^k + 1 - 2*((k:ℝ)+2)*u^(k+1) +
  ((k:ℝ)+1)*u^(k+2) + ((k:ℝ)+2)*u^k * (Q k u - Q k 1)) / 2

noncomputable def H (k : ℕ) (u : ℝ) : ℝ := ((k:ℝ)+1) * u^(k+2) * (((k:ℝ)+2)*u^k + 1 -
  2*((k:ℝ)+2)*u^(k+1) + ((k:ℝ)+1)*u^(k+2)) / 2 - u * be k u / 2

lemma Q_deriv (k : ℕ) {u : ℝ} (hu : 0 < u) : HasDerivAt (Q k) ((u^(k+1))⁻¹) u := by
  have hu0 := hu.ne'
  rcases k with _|j
  · exact (Real.hasDerivAt_log hu0).congr_deriv (by simp)
  · have h := ((hasDerivAt_pow (j+1) u).inv (pow_ne_zero _ hu0)).neg.div_const ((j+1 : ℕ) : ℝ)
    refine h.congr_deriv ?_
    simp
    field_simp
    ring

lemma be_eq (k : ℕ) {u : ℝ} (hu : 0 < u) : cc k * u^(2*k+1) * (Q k 1 - Q k u) = be k u := by
  have hu0 := hu.ne'
  unfold Q be
  split_ifs with h
  · simp [h]; ring
  · field_simp
    ring

lemma be_cont (k : ℕ) : Continuous (be k) := by
  unfold be
  split_ifs
  · exact continuous_const.mul Real.continuous_mul_log.neg
  · fun_prop

lemma P_deriv (k : ℕ) {u : ℝ} (hu : 0 < u) :
    HasDerivAt (P k) (cc k * ((k:ℝ)+1)/2 * u^k * (1-u)^2 / u) u := by
  have hu0 := hu.ne'
  have h := (((((((hasDerivAt_pow k u).const_mul ((k:ℝ)+2)).add_const 1).sub
    ((hasDerivAt_pow (k+1) u).const_mul (2*((k:ℝ)+2)))).add
    ((hasDerivAt_pow (k+2) u).const_mul ((k:ℝ)+1))).add
    (((hasDerivAt_pow k u).const_mul ((k:ℝ)+2)).mul
    ((Q_deriv k hu).sub_const (Q k 1)))).const_mul ((k:ℝ)+1)).div_const 2
  refine h.congr_deriv ?_
  cases k <;> simp [Q, cc, pow_succ] <;> field_simp <;> ring

lemma P_neg (k : ℕ) {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : P k u < 0 := by
  have h1 : P k 1 = 0 := by unfold P; ring
  rw [← h1]
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc u 1)
    (fun x hx => (P_deriv k (hu0.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => (P_deriv k (hu0.trans_le (interior_subset hx).1)).hasDerivWithinAt)
    (fun x hx => ?_) (left_mem_Icc.2 hu1.le) (right_mem_Icc.2 hu1.le) hu1
  rw [interior_Icc] at hx
  have := hu0.trans hx.1
  have := sub_pos.2 hx.2
  unfold cc
  positivity

lemma H_eq (k : ℕ) {u : ℝ} (hu : 0 < u) : H k u = u^(k+2) * P k u := by
  unfold H P
  rw [← be_eq k hu, cc]
  ring

lemma H_deriv (k : ℕ) {u : ℝ} (hu : 0 < u) : HasDerivAt (H k) (al k u - be k u) u := by
  have hu0 := hu.ne'
  have h := (hasDerivAt_pow (k+2) u).mul (P_deriv k hu)
  refine (h.congr_of_eventuallyEq ((eventually_gt_nhds hu).mono fun v => H_eq k)).congr_deriv ?_
  have e : (k:ℝ) * be k u = cc k * (u^(k+1) - u^(2*k+1)) := by
    unfold be
    split_ifs with hk
    · simp [hk]
    · field_simp
  rw [← be_eq k hu] at e ⊢
  simp only [al, P, cc, Nat.add_one_sub_one] at e ⊢
  push_cast
  linear_combination (norm := (field_simp; ring)) (-1/2 : ℝ) * e

variable {k : ℕ} {T : ℝ} {F f : ℝ → ℝ}

lemma F_strict (hD : Distribution T F f) : StrictMonoOn F (Icc 0 T) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 T) hD.cdf_cont.continuousOn
    (fun x hx => (hD.hasDeriv x (by rwa [interior_Icc] at hx)).hasDerivWithinAt)
    fun x hx => hD.density_pos x (interior_subset hx)

lemma F_pos (hD : Distribution T F f) {x : ℝ} (hx : x ∈ Ioc 0 T) : 0 < F x :=
  hD.left ▸ F_strict hD ⟨le_rfl, hx.1.le.trans hx.2⟩ ⟨hx.1.le, hx.2⟩ hx.1

lemma B_pointwise (t x : ℝ) :
    maxDensity k F f x * (∫ s in 0..min t x, givenCDF k F x s * s * givenDensity k F f x s) =
      cc k * (f x * (F x ^ (k+1))⁻¹ * ∫ s in 0..min t x, s * f s * F s ^ (2*k+1)) := by
  have h1 : ∀ s, givenCDF k F x s * s * givenDensity k F f x s =
      ((k:ℝ)+1) * ((F x ^ (k+1))⁻¹)^2 * (s * f s * F s ^ (2*k+1)) := fun s => by
    unfold givenCDF givenDensity; ring
  simp_rw [h1, intervalIntegral.integral_const_mul, maxDensity, cc]
  by_cases ha : F x ^ (k+1) = 0
  · simp [ha]
  · field_simp

lemma L_eq (hD : Distribution T F f) {s : ℝ} (hs : s ∈ Ioc 0 T) :
    ∫ x in s..T, f x * (F x ^ (k+1))⁻¹ = Q k 1 - Q k (F s) := by
  have hFpos : ∀ x ∈ Icc s T, 0 < F x := fun x hx => F_pos hD ⟨hs.1.trans_le hx.1, hx.2⟩
  rw [← hD.right]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.2 (f := fun x => Q k (F x))
    (fun x hx => ((Q_deriv k (hFpos x hx)).continuousAt.comp
      hD.cdf_cont.continuousAt).continuousWithinAt)
    (fun x hx => ((Q_deriv k (hFpos x (Ioo_subset_Icc_self hx))).comp x
      (hD.hasDeriv x ⟨hs.1.trans hx.1, hx.2⟩)).congr_deriv (mul_comm _ _))
    (((hD.density_cont.mono (Icc_subset_Icc_left hs.1.le)).mul
      ((hD.cdf_cont.continuousOn.pow _).inv₀ fun x hx =>
        pow_ne_zero _ (hFpos x hx).ne')).intervalIntegrable_of_Icc hs.2)

lemma B_eq (hD : Distribution T F f) {t : ℝ} (ht0 : 0 < t) (htT : t ≤ T) :
    ∫ x in 0..T, maxDensity k F f x *
      (∫ s in 0..min t x, givenCDF k F x s * s * givenDensity k F f x s) =
    ∫ s in 0..t, s * f s * be k (F s) := by
  simp_rw [B_pointwise]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (ht0.le.trans htT),
    intervalIntegral.integral_of_le ht0.le]
  set g : ℝ → ℝ → ℝ := fun x s => (Iic x).indicator
    (fun s => f x * (F x ^ (k+1))⁻¹ * (s * f s * F s ^ (2*k+1))) s with hg
  have hf : IntegrableOn f (Ioc 0 T) :=
    hD.density_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsf : IntegrableOn (fun s => s * f s) (Ioc 0 t) :=
    (continuousOn_id.mul (hD.density_cont.mono
      (Icc_subset_Icc_right htT))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hint : Integrable (Function.uncurry g)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (Ioc 0 t))) := by
    refine (hf.mul_prod hsf).mono' ?_ ?_
    · have := hD.density_meas
      have := hD.cdf_cont.measurable
      exact ((by fun_prop : Measurable fun p : ℝ × ℝ =>
        f p.1 * (F p.1 ^ (k+1))⁻¹ * (p.2 * f p.2 * F p.2 ^ (2*k+1))).indicator
        (measurableSet_le measurable_snd measurable_fst)).aestronglyMeasurable
    · rw [Measure.prod_restrict]
      refine ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) ?_
      rintro ⟨x, s⟩ ⟨hx, hs⟩
      have hfx := (hD.density_pos x (Ioc_subset_Icc_self hx)).le
      have hfs := mul_nonneg hs.1.le (hD.density_pos s ⟨hs.1.le, hs.2.trans htT⟩).le
      simp only [Function.uncurry_apply_pair, hg, indicator_apply, mem_Iic]
      split_ifs with h
      · have hx0 := hD.cdf_nonneg x
        have hs0 := hD.cdf_nonneg s
        have h1 : (F x ^ (k+1))⁻¹ * F s ^ (2*k+1) ≤ 1 :=
          inv_mul_le_one_of_le₀ ((pow_le_pow_left₀ hs0 (hD.cdf_mono h) _).trans
            (pow_le_pow_of_le_one hx0 (hD.cdf_le_one x) (by omega))) (by positivity)
        rw [Real.norm_of_nonneg (by positivity)]
        linarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hfx hfs)]
      · rw [norm_zero]
        exact mul_nonneg hfx hfs
  have h1 : ∫ x in Ioc 0 T, f x * (F x ^ (k+1))⁻¹ * ∫ s in 0..min t x, s * f s * F s ^ (2*k+1)
      = ∫ x in Ioc 0 T, ∫ s in Ioc 0 t, g x s := by
    refine setIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
    simp only [hg]
    rw [setIntegral_indicator measurableSet_Iic, Ioc_inter_Iic, integral_const_mul,
      intervalIntegral.integral_of_le (le_min ht0.le hx.1.le)]
  rw [h1, integral_integral_swap hint, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  have hs' : s ∈ Ioc 0 T := ⟨hs.1, hs.2.trans htT⟩
  have e : (fun x => g x s) = (Ici s).indicator
      fun x => f x * (F x ^ (k+1))⁻¹ * (s * f s * F s ^ (2*k+1)) := rfl
  have e2 : Ioc 0 T ∩ Ici s = Icc s T :=
    Set.ext fun y => ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hs.1.trans_le h.1, h.2⟩, h.1⟩⟩
  rw [e, setIntegral_indicator measurableSet_Ici, e2, integral_mul_const, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hs'.2, L_eq hD hs', ← be_eq k (F_pos hD hs')]
  ring

lemma main_proof : ∀ (k : ℕ) (T : ℝ) (F f : ℝ → ℝ), 0 < T → Distribution T F f →
    ∃ t ∈ Ioo 0 T, gap k F f T t = 0 := by
  intro k T F f hT hD
  have hGc : Continuous fun s => H k (F s) := by
    have := be_cont k
    have := hD.cdf_cont
    unfold H
    fun_prop
  have hG : ∀ s ∈ Ioo 0 T, H k (F s) < 0 := fun s hs => by
    have h0 := F_pos hD ⟨hs.1, hs.2.le⟩
    rw [H_eq k h0]
    exact mul_neg_of_pos_of_neg (pow_pos h0 _)
      (P_neg k h0 (hD.right ▸ F_strict hD ⟨hs.1.le, hs.2.le⟩ ⟨hT.le, le_rfl⟩ hs.2))
  have hgap : ∀ t ∈ Ioc 0 T, gap k F f T t = t * H k (F t) - ∫ s in 0..t, H k (F s) := by
    intro t ht
    have hI : ∀ g : ℝ → ℝ, Continuous g → IntervalIntegrable (fun s => s * f s * g (F s)) volume 0 t :=
      fun g hg => (((continuousOn_id.mul hD.density_cont).mul
        (hg.comp_continuousOn hD.cdf_cont.continuousOn)).mono
        (Icc_subset_Icc_right ht.2)).intervalIntegrable_of_Icc ht.1.le
    have hal := hI (al k) (by unfold al; fun_prop)
    have hbe := hI (be k) (be_cont k)
    have hHi := hGc.intervalIntegrable (μ := volume) 0 t
    have eA : ∫ s in 0..t, secondCDF k F s * s * secondDensity k F f s =
        ∫ s in 0..t, s * f s * al k (F s) := by
      congr 1; funext s; simp only [secondCDF, secondDensity, al, cc]; ring
    rw [gap, B_eq hD ht.1 ht.2, eA, ← intervalIntegral.integral_sub hal hbe, eq_sub_iff_add_eq',
      ← intervalIntegral.integral_add hHi (hal.sub hbe),
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1.le (f := fun s => s * H k (F s))]
    · simp
    · exact (continuous_id.mul hGc).continuousOn
    · intro s hs
      have hsT := hs.2.trans_le ht.2
      have h := (hasDerivAt_id s).mul
        ((H_deriv k (F_pos hD ⟨hs.1, hsT.le⟩)).comp s (hD.hasDeriv s ⟨hs.1, hsT⟩))
      exact h.congr_deriv (by simp only [id, Function.comp]; ring)
    · exact hHi.add (hal.sub hbe)
  obtain ⟨t1, ht1, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT.le) hGc.continuousOn
  have hG0 : H k (F 0) = 0 := by simp [H, hD.left]
  have hGT : H k (F T) = 0 := by
    have : be k 1 = 0 := by simp [be]
    rw [hD.right, H, this]
    ring
  have hlt : H k (F t1) < 0 :=
    (hmin (show T/2 ∈ Icc 0 T from ⟨by linarith, by linarith⟩)).trans_lt
      (hG _ ⟨by linarith, by linarith⟩)
  have ht10 : 0 < t1 := ht1.1.lt_of_ne (by rintro rfl; linarith)
  have g1 := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt ht10
    continuousOn_const hGc.continuousOn (fun x hx => hmin ⟨hx.1.le, hx.2.trans ht1.2⟩)
    ⟨0, left_mem_Icc.2 ht10.le, hlt.trans_eq hG0.symm⟩
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at g1
  have g2 := intervalIntegral.intervalIntegral_pos_of_pos_on (f := fun s => -H k (F s))
    (hGc.neg.intervalIntegrable 0 T) (fun s hs => neg_pos.2 (hG s hs)) hT
  rw [intervalIntegral.integral_neg] at g2
  have g3 : 0 < T * H k (F T) - ∫ s in 0..T, H k (F s) := by
    rw [hGT]; linarith
  have hc : Continuous fun t => t * H k (F t) - ∫ s in 0..t, H k (F s) :=
    (continuous_id.mul hGc).sub
      (intervalIntegral.continuous_primitive (fun _ _ => hGc.intervalIntegrable _ _) 0)
  obtain ⟨t, ht, h0⟩ := intermediate_value_Ioo ht1.2 hc.continuousOn ⟨sub_neg.2 g1, g3⟩
  have ht0 := ht10.trans ht.1
  exact ⟨t, ⟨ht0, ht.2⟩, (hgap t ⟨ht0, ht.2.le⟩).trans h0⟩

end OMA.P197896

theorem OMA.solution : type_of% @OMA.S_mo_197896.main := OMA.P197896.main_proof
