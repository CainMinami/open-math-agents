import OMAStatements.S_arxiv_2201_00410_c2
import Mathlib

namespace MVSub

open OMA.S_arxiv_2201_00410_c2 MeasureTheory Real Set

/-- normalised Lebesgue measure on `(-π, π]` -/
noncomputable def m : Measure ℝ := (ENNReal.ofReal (2 * π))⁻¹ • volume.restrict (Ioc (-π) π)

lemma two_pi_pos' : (0 : ℝ) < 2 * π := by positivity

instance : IsProbabilityMeasure m := by
  constructor
  rw [m, Measure.smul_apply, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioc, show π - -π = 2 * π by ring, smul_eq_mul]
  exact ENNReal.inv_mul_cancel (by simpa using Real.pi_pos) ENNReal.ofReal_ne_top

lemma int_m (f : ℝ → ℝ) : ∫ x, f x ∂m = (2 * π)⁻¹ * ∫ x in (-π)..π, f x := by
  rw [m, integral_smul_measure, intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
    ENNReal.toReal_inv, ENNReal.toReal_ofReal two_pi_pos'.le, smul_eq_mul]

lemma integrable_m {f : ℝ → ℝ} (hf : Continuous f) : Integrable f m := by
  refine Integrable.smul_measure ?_ (ENNReal.inv_ne_top.2 (by simpa using Real.pi_pos))
  exact (hf.integrableOn_Icc).mono_set Ioc_subset_Icc_self

noncomputable def a (k : ℕ) (n : ℤ) : ℝ := ∫ x, cos x ^ k * cos (n * x) ∂m

lemma a_zero (n : ℤ) : a 0 n = if n = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; simp [a]
  · have hn : (n : ℝ) ≠ 0 := by exact_mod_cast h
    rw [a, int_m]
    simp only [pow_zero, one_mul]
    rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hn, integral_cos]
    have h1 : sin ((n : ℝ) * -π) = 0 := by rw [mul_neg, sin_neg, sin_int_mul_pi, neg_zero]
    rw [h1, sin_int_mul_pi]; simp

lemma a_succ (k : ℕ) (n : ℤ) : a (k + 1) n = (a k (n + 1) + a k (n - 1)) / 2 := by
  rw [a, a, a, ← integral_add (integrable_m (by fun_prop)) (integrable_m (by fun_prop)),
    ← integral_div]
  congr 1
  ext x
  have h1 : cos (((n + 1 : ℤ) : ℝ) * x) = cos (n * x) * cos x - sin (n * x) * sin x := by
    rw [← cos_add]; congr 1; push_cast; ring
  have h2 : cos (((n - 1 : ℤ) : ℝ) * x) = cos (n * x) * cos x + sin (n * x) * sin x := by
    rw [← cos_sub]; congr 1; push_cast; ring
  rw [h1, h2]; ring

lemma a_odd (k : ℕ) : ∀ n : ℤ, Odd (n + k) → a k n = 0 := by
  induction k with
  | zero =>
    intro n hn
    rw [a_zero, if_neg]
    rintro rfl
    simp at hn
  | succ k ih =>
    intro n hn
    rw [a_succ, ih, ih]
    · simp
    · push_cast at hn
      have h2 := hn.sub_even even_two
      rwa [show n + ((k : ℤ) + 1) - 2 = n - 1 + k by ring] at h2
    · push_cast at hn
      rwa [show n + ((k : ℤ) + 1) = n + 1 + k by ring] at hn

lemma iterate_eq (V : ℤ × ℤ → ℝ) (p : ℤ × ℤ)
    (hV : ∀ n : ℤ × ℤ, Even ((n.1 + n.2) - (p.1 + p.2)) → V n = 0) (k : ℕ) :
    (H V)^[k] (delta p) = fun n => a k (n.1 - p.1) * a k (n.2 - p.2) := by
  induction k with
  | zero =>
    ext n
    simp only [Function.iterate_zero, id, delta, a_zero, sub_eq_zero, Prod.ext_iff]
    by_cases h1 : n.1 = p.1 <;> by_cases h2 : n.2 = p.2 <;> simp [h1, h2]
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    ext n
    have hz : V n * (a k (n.1 - p.1) * a k (n.2 - p.2)) = 0 := by
      by_cases h : Even ((n.1 + n.2) - (p.1 + p.2))
      · rw [hV n h, zero_mul]
      · rw [Int.not_even_iff_odd] at h
        rcases Int.even_or_odd ((n.1 - p.1) + k) with h1 | h1
        · rw [a_odd k (n.2 - p.2), mul_zero, mul_zero]
          have h3 := (h.sub_even h1).add_even (even_two_mul (k : ℤ))
          rwa [show n.1 + n.2 - (p.1 + p.2) - (n.1 - p.1 + k) + 2 * (k : ℤ) = n.2 - p.2 + k by
            ring] at h3
        · rw [a_odd k _ h1, zero_mul, mul_zero]
    simp only [H, D]
    rw [hz, a_succ, a_succ, show n.1 + 1 - p.1 = n.1 - p.1 + 1 by ring,
      show n.1 - 1 - p.1 = n.1 - p.1 - 1 by ring, show n.2 + 1 - p.2 = n.2 - p.2 + 1 by ring,
      show n.2 - 1 - p.2 = n.2 - p.2 - 1 by ring]
    ring

lemma cos_preimage_null {N : Set ℝ} (hN : volume N = 0) :
    volume (cos ⁻¹' N ∩ Ioc (-π) π) = 0 := by
  have hI : volume (arccos '' (N ∩ Ioo (-1) 1)) = 0 := by
    apply addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    · intro x hx
      exact (differentiableAt_arccos.2 ⟨by linarith [hx.2.1], by linarith [hx.2.2]⟩)
        |>.differentiableWithinAt
    · exact measure_mono_null inter_subset_left hN
  have hJ : volume (-(arccos '' (N ∩ Ioo (-1) 1))) = 0 := by
    rw [Measure.measure_neg]; exact hI
  have hF : volume ({0, π} : Set ℝ) = 0 := (Set.toFinite _).measure_zero _
  refine measure_mono_null (t := (arccos '' (N ∩ Ioo (-1) 1) ∪ -(arccos '' (N ∩ Ioo (-1) 1)))
    ∪ {0, π}) ?_ (measure_union_null (measure_union_null hI hJ) hF)
  have key : ∀ x, 0 < x → x < π → cos x ∈ N → x ∈ arccos '' (N ∩ Ioo (-1) 1) := by
    intro x h0 h1 hx
    refine ⟨cos x, ⟨hx, ?_, ?_⟩, arccos_cos h0.le h1.le⟩
    · rw [← cos_pi]; exact cos_lt_cos_of_nonneg_of_le_pi h0.le le_rfl h1
    · rw [← cos_zero]; exact cos_lt_cos_of_nonneg_of_le_pi le_rfl h1.le h0
  rintro x ⟨hx, h1, h2⟩
  rcases lt_trichotomy x 0 with h | h | h
  · left; right
    exact key (-x) (by linarith) (by linarith) (by rw [cos_neg]; exact hx)
  · right; left; exact h
  · rcases h2.lt_or_eq with h3 | h3
    · left; left; exact key x h h3 hx
    · right; right; exact h3

lemma m_cos_null {N : Set ℝ} (hNm : MeasurableSet N) (hN : volume N = 0) : m (cos ⁻¹' N) = 0 := by
  rw [m, Measure.smul_apply, Measure.restrict_apply (measurable_cos hNm), cos_preimage_null hN,
    smul_zero]

lemma m_pos {A : Set ℝ} (hA : IsOpen A) (h : (A ∩ Ioo (-π) π).Nonempty) : 0 < m A := by
  rw [m, Measure.smul_apply, Measure.restrict_apply hA.measurableSet, smul_eq_mul]
  refine ENNReal.mul_pos (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) ?_
  have h1 : 0 < volume (A ∩ Ioo (-π) π) := (hA.inter isOpen_Ioo).measure_pos _ h
  exact (h1.trans_le (measure_mono (inter_subset_inter_right _ Ioo_subset_Ioc_self))).ne'

noncomputable def g (t : ℝ × ℝ) : ℝ := cos t.1 * cos t.2

lemma g_cont : Continuous g := by unfold g; fun_prop

end MVSub

open MVSub MeasureTheory Real Set in
theorem OMA.solution : type_of% @OMA.S_arxiv_2201_00410_c2.main := by
  intro V p hV
  refine ⟨(m.prod m).map g, Measure.isProbabilityMeasure_map g_cont.aemeasurable, ?_, ?_, ?_, ?_⟩
  · intro k
    rw [iterate_eq V p hV k, integral_map g_cont.aemeasurable (by fun_prop)]
    simp only [sub_self, g, mul_pow]
    rw [integral_prod_mul (fun x => cos x ^ k) (fun x => cos x ^ k)]
    simp [a]
  · refine Measure.AbsolutelyContinuous.mk fun N hNm hN => ?_
    rw [Measure.map_apply g_cont.measurable hNm,
      Measure.measure_prod_null (g_cont.measurable hNm)]
    have h0 : ∀ᵐ x ∂m, cos x ≠ 0 := by
      have := m_cos_null (MeasurableSet.singleton (0 : ℝ)) (by simp)
      rw [ae_iff]
      simpa [Set.preimage] using this
    filter_upwards [h0] with x hx
    have hE : Prod.mk x ⁻¹' (g ⁻¹' N) = cos ⁻¹' ((fun y => cos x * y) ⁻¹' N) := rfl
    rw [hE]
    apply m_cos_null (measurable_const_mul _ hNm)
    rw [Real.volume_preimage_mul_left hx, hN, mul_zero]
  · rw [Measure.map_apply g_cont.measurable measurableSet_Icc.compl]
    have : g ⁻¹' (Icc (-1) 1)ᶜ = ∅ := by
      ext t
      simp only [mem_preimage, mem_compl_iff, mem_empty_iff_false, iff_false, not_not]
      have h : |g t| ≤ 1 := by
        rw [g, abs_mul]
        exact mul_le_one₀ (abs_cos_le_one _) (abs_nonneg _) (abs_cos_le_one _)
      exact abs_le.1 h
    rw [this, measure_empty]
  · intro U hU hne
    obtain ⟨y, hyU, hy⟩ : (U ∩ Ioo (-1) 1).Nonempty := by
      obtain ⟨x, hxU, hx⟩ := hne
      rw [← closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)] at hx
      exact mem_closure_iff.1 hx U hU hxU
    rw [Measure.map_apply g_cont.measurable hU.measurableSet]
    have hmem : (arccos y, (0 : ℝ)) ∈ g ⁻¹' U := by
      simp only [mem_preimage, g, cos_zero, mul_one]
      rwa [cos_arccos hy.1.le hy.2.le]
    obtain ⟨A, B, hA, hB, hyA, h0B, hAB⟩ :=
      isOpen_prod_iff.1 (hU.preimage g_cont) _ _ hmem
    refine lt_of_lt_of_le ?_ (measure_mono hAB)
    rw [Measure.prod_prod]
    have hpi := Real.pi_pos
    refine ENNReal.mul_pos (m_pos hA ⟨_, hyA, ?_, ?_⟩).ne' (m_pos hB ⟨_, h0B, ?_, ?_⟩).ne'
    · linarith [arccos_nonneg y]
    · have : arccos y < arccos (-1) := arccos_lt_arccos le_rfl hy.1 hy.2.le
      rwa [arccos_neg_one] at this
    · linarith
    · exact hpi
