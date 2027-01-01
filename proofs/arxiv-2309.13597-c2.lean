import OMAStatements.S_arxiv_2309_13597_c2
import Mathlib

namespace KA2309
open MeasureTheory OMA.S_arxiv_2309_13597_c2

noncomputable def tv (a e : ℝ) : ℝ → ℝ := (Set.Ioc a (a + e)).indicator 1

lemma ip_sigma {α T a e τ : ℝ} (hα : 1 / 2 < α) (ha : 0 ≤ a) (_he : 0 < e) (hT : a + e ≤ T)
    (h1 : a ≤ τ) (h2 : τ ≤ a + e) :
    ip T (sigma α τ) (tv a e) = (a + e - τ) ^ α / (α * Real.Gamma α) := by
  have hf : (fun ξ => sigma α τ ξ * tv a e ξ) =
      (Set.Ioc τ (a + e)).indicator (fun ξ => (ξ - τ) ^ (α - 1) / Real.Gamma α) := by
    funext ξ
    unfold sigma tv
    by_cases h : ξ ∈ Set.Ioc τ (a + e)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show ξ ∈ Set.Ioc a (a + e) from ⟨lt_of_le_of_lt h1 h.1, h.2⟩), if_pos h.1]
      simp
    · rw [Set.indicator_of_notMem h]
      by_cases h3 : τ < ξ
      · rw [Set.indicator_of_notMem (fun h4 => h ⟨h3, h4.2⟩)]; simp
      · simp [h3]
  unfold ip
  rw [hf, intervalIntegral.integral_of_le (by linarith), setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (show Set.Ioc τ (a + e) ⊆ Set.Ioc 0 T from fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩),
    ← intervalIntegral.integral_of_le h2, intervalIntegral.integral_div,
    intervalIntegral.integral_comp_sub_right (fun x => x ^ (α - 1)) τ,
    integral_rpow (Or.inl (by linarith))]
  have : α - 1 + 1 = α := by ring
  rw [this, sub_self, Real.zero_rpow (by linarith)]
  field_simp
  ring

lemma ip_sigma_zero {α T a e τ : ℝ} (h2 : a + e ≤ τ) : ip T (sigma α τ) (tv a e) = 0 := by
  have hf : (fun ξ => sigma α τ ξ * tv a e ξ) = fun _ => 0 := by
    funext ξ
    unfold sigma tv
    by_cases h3 : τ < ξ
    · rw [Set.indicator_of_notMem (fun h4 => by linarith [h4.2])]; simp
    · simp [h3]
  unfold ip
  rw [hf]; simp

lemma cov_le {α T t s e : ℝ} (hα : 1 / 2 < α) (hs : 0 ≤ s) (ht : t ≤ T) (he : 0 < e)
    (hst : e ≤ t - s) :
    covForm α T t s (tv (T - t) e) ≤ e * (e ^ α / (α * Real.Gamma α)) ^ 2 := by
  set K := e ^ α / (α * Real.Gamma α) with hK
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  have hα0 : 0 < α := by linarith
  unfold covForm
  rw [intervalIntegral.integral_of_le (by linarith)]
  have h1 : ∫ τ in Set.Ioc (T - t) (T - s), (ip T (sigma α τ) (tv (T - t) e)) ^ 2 ≤
      ∫ τ in Set.Ioc (T - t) (T - s),
        (Set.Ioc (T - t) (T - t + e)).indicator (fun _ => K ^ 2) τ := by
    apply integral_mono_of_nonneg
    · exact Filter.Eventually.of_forall (fun τ => sq_nonneg _)
    · exact (integrableOn_const (by simp)).indicator measurableSet_Ioc
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
      by_cases h : τ ≤ T - t + e
      · rw [Set.indicator_of_mem (show τ ∈ Set.Ioc (T - t) (T - t + e) from ⟨hτ.1, h⟩),
          ip_sigma hα (by linarith) he (by linarith) hτ.1.le h]
        apply pow_le_pow_left₀
        · exact div_nonneg (Real.rpow_nonneg (by linarith) _) (by positivity)
        · rw [hK]
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact Real.rpow_le_rpow (by linarith) (by linarith [hτ.1]) hα0.le
      · rw [Set.indicator_of_notMem (fun h' => h h'.2), ip_sigma_zero (by linarith)]
        simp
  refine h1.trans (le_of_eq ?_)
  rw [setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (show Set.Ioc (T - t) (T - t + e) ⊆ Set.Ioc (T - t) (T - s) from fun x hx => ⟨hx.1, by linarith [hx.2]⟩)]
  simp [he.le]

lemma ip_ind {T t e : ℝ} (ht : t ≤ T) (he : 0 < e) (hst : e < t) (c : ℝ) :
    ip T (fun ξ => c * (Set.Ioo (T - t) T).indicator 1 ξ) (tv (T - t) e) = c * e := by
  have hf : (fun ξ => c * (Set.Ioo (T - t) T).indicator 1 ξ * tv (T - t) e ξ) =
      (Set.Ioc (T - t) (T - t + e)).indicator (fun _ => c) := by
    funext ξ
    unfold tv
    by_cases h : ξ ∈ Set.Ioc (T - t) (T - t + e)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h,
        Set.indicator_of_mem (show ξ ∈ Set.Ioo (T - t) T from ⟨h.1, by linarith [h.2]⟩)]
      simp
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]; simp
  unfold ip
  rw [hf, intervalIntegral.integral_of_le (by linarith), setIntegral_indicator measurableSet_Ioc,
    Set.inter_eq_right.mpr (show Set.Ioc (T - t) (T - t + e) ⊆ Set.Ioc 0 T from fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)]
  simp [he.le, mul_comm]

lemma tv_mem (T a e : ℝ) : MemLp (tv a e) 2 (volume.restrict (Set.Ioo 0 T)) := by
  unfold tv
  exact (memLp_const (1 : ℝ)).indicator measurableSet_Ioc

end KA2309

open KA2309 OMA.S_arxiv_2309_13597_c2 Filter Topology in
theorem OMA.solution : type_of% @OMA.S_arxiv_2309_13597_c2.main := by
  intro α T t s c hα hα1 hs hst ht hc
  have hG : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  have hα0 : 0 < α := by linarith
  have hev : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e < t - s := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds (sub_pos.mpr hst))]
      with e h1 h2 using ⟨h1, h2⟩
  constructor
  · rintro ⟨C, hC⟩
    have h : ∀ᶠ e : ℝ in 𝓝[>] 0, c ^ 2 ≤ |C| * e := by
      filter_upwards [hev] with e he
      have h1 := hC _ (tv_mem T (T - t) e)
      have h2 := cov_le (T := T) hα hs ht he.1 he.2.le
      have h0 : 0 ≤ covForm α T t s (tv (T - t) e) := by
        unfold covForm
        exact intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
      have h3 : ip T (fun ξ => c * sigma α (T - t) ξ) (tv (T - t) e) =
          c * (e ^ α / (α * Real.Gamma α)) := by
        have := ip_sigma (T := T) (a := T - t) (e := e) (τ := T - t) hα (by linarith) he.1
          (by linarith [he.2]) le_rfl (by linarith [he.1])
        rw [add_sub_cancel_left] at this
        rw [← this]
        unfold ip
        rw [← intervalIntegral.integral_const_mul]
        congr 1; funext ξ; ring
      rw [h3] at h1
      set K := e ^ α / (α * Real.Gamma α) with hK
      have hKp : 0 < K := div_pos (Real.rpow_pos_of_pos he.1 _) (by positivity)
      have h4 : (c * K) ^ 2 ≤ |C| * (e * K ^ 2) :=
        h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) h0).trans
          (mul_le_mul_of_nonneg_left h2 (abs_nonneg C)))
      have h5 : c ^ 2 * K ^ 2 ≤ (|C| * e) * K ^ 2 := by nlinarith
      exact le_of_mul_le_mul_right h5 (by positivity)
    have hl : Tendsto (fun e : ℝ => |C| * e) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun e : ℝ => |C| * e) (𝓝 0) (𝓝 (|C| * 0)) :=
        (continuous_const.mul continuous_id).tendsto 0
      rw [mul_zero] at this
      exact this.mono_left nhdsWithin_le_nhds
    have := ge_of_tendsto hl h
    have : 0 < c ^ 2 := by positivity
    linarith
  · rintro ⟨C, hC⟩
    set D := |C| * (1 / (α * Real.Gamma α)) ^ 2 with hD
    have h : ∀ᶠ e : ℝ in 𝓝[>] 0, c ^ 2 ≤ D * e ^ (2 * α - 1) := by
      filter_upwards [hev] with e he
      have h1 := hC _ (tv_mem T (T - t) e)
      have h2 := cov_le (T := T) hα hs ht he.1 he.2.le
      have h0 : 0 ≤ covForm α T t s (tv (T - t) e) := by
        unfold covForm
        exact intervalIntegral.integral_nonneg (by linarith) (fun _ _ => sq_nonneg _)
      rw [ip_ind ht he.1 (by linarith [he.2])] at h1
      have h4 : (c * e) ^ 2 ≤ |C| * (e * (e ^ α / (α * Real.Gamma α)) ^ 2) :=
        h1.trans ((mul_le_mul_of_nonneg_right (le_abs_self C) h0).trans
          (mul_le_mul_of_nonneg_left h2 (abs_nonneg C)))
      have h6 : e * (e ^ α) ^ 2 = e ^ (2 * α - 1) * e ^ 2 := by
        rw [← Real.rpow_natCast (e ^ α) 2, ← Real.rpow_mul he.1.le, ← Real.rpow_natCast e 2,
          ← Real.rpow_add he.1]
        nth_rewrite 1 [← Real.rpow_one e]
        rw [← Real.rpow_add he.1]
        congr 1; push_cast; ring
      have h5 : c ^ 2 * e ^ 2 ≤ (D * e ^ (2 * α - 1)) * e ^ 2 := by
        calc c ^ 2 * e ^ 2 = (c * e) ^ 2 := by ring
          _ ≤ _ := h4
          _ = D * (e * (e ^ α) ^ 2) := by rw [hD]; ring
          _ = _ := by rw [h6]; ring
      have := he.1
      exact le_of_mul_le_mul_right h5 (by positivity)
    have hl : Tendsto (fun e : ℝ => D * e ^ (2 * α - 1)) (𝓝[>] 0) (𝓝 0) := by
      have h7 : ContinuousAt (fun e : ℝ => D * e ^ (2 * α - 1)) 0 :=
        continuousAt_const.mul (Real.continuousAt_rpow_const _ _ (Or.inr (by linarith)))
      have h8 := h7.tendsto
      rw [Real.zero_rpow (by linarith), mul_zero] at h8
      exact h8.mono_left nhdsWithin_le_nhds
    have := ge_of_tendsto hl h
    have : 0 < c ^ 2 := by positivity
    linarith
