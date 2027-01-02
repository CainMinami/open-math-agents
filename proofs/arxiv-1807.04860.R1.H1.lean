import OMAReductions.R_arxiv_1807_04860_R1
import Mathlib

namespace Arxiv180704860H1

open MeasureTheory ProbabilityTheory Filter Real Set
open scoped ENNReal NNReal Topology BigOperators RealInnerProductSpace

private lemma mp_integral_comp {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {f : α → β} (hf : MeasurePreserving f μ ν)
    {g : β → ℝ} (hg : AEStronglyMeasurable g ν) :
    ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hf.map_eq, integral_map hf.measurable.aemeasurable (by rwa [hf.map_eq])]

private lemma hasDerivAt_eq {f : ℝ → ℝ} {a b x : ℝ} (h : HasDerivAt f a x) (heq : a = b) :
    HasDerivAt f b x := heq ▸ h

private lemma measure_inter_ae_right {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (ht : μ tᶜ = 0) : μ (s ∩ t) = μ s := by
  refine le_antisymm (measure_mono inter_subset_left) ?_
  calc μ s ≤ μ ((s ∩ t) ∪ tᶜ) := measure_mono fun x hx => by
        by_cases h : x ∈ t; exact Or.inl ⟨hx, h⟩; exact Or.inr h
    _ ≤ μ (s ∩ t) + μ tᶜ := measure_union_le _ _
    _ = μ (s ∩ t) := by rw [ht, add_zero]

private lemma measure_union_null_r {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {s t : Set α} (ht : μ t = 0) : μ (s ∪ t) = μ s :=
  le_antisymm (le_trans (measure_union_le s t) (by rw [ht, add_zero])) (measure_mono subset_union_left)

-- ============================================================================
-- Section 1: Uniform measures on [0, 2π] and [0, 1], wrap2pi, and Box-Muller
-- ============================================================================

private noncomputable def unif2pi : Measure ℝ :=
  ProbabilityTheory.cond volume (Icc (0 : ℝ) (2 * Real.pi))

private noncomputable def unif01 : Measure ℝ :=
  ProbabilityTheory.cond volume (Icc (0 : ℝ) 1)

private lemma volume_Icc_two_pi :
    volume (Icc (0 : ℝ) (2 * Real.pi)) = ENNReal.ofReal (2 * Real.pi) := by
  rw [Real.volume_Icc, sub_zero]

private lemma volume_Icc_two_pi_ne_zero :
    volume (Icc (0 : ℝ) (2 * Real.pi)) ≠ 0 := by
  rw [volume_Icc_two_pi]
  exact ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity))

private lemma volume_Icc_two_pi_ne_top :
    volume (Icc (0 : ℝ) (2 * Real.pi)) ≠ ∞ := by
  rw [volume_Icc_two_pi]
  exact ENNReal.ofReal_ne_top

private lemma volume_Icc_unit :
    volume (Icc (0 : ℝ) 1) = 1 := by
  rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

private instance instIsProbUnif2pi : IsProbabilityMeasure unif2pi := ⟨by
  rw [unif2pi, ProbabilityTheory.cond, Measure.smul_apply, Measure.restrict_apply_univ,
    smul_eq_mul, ENNReal.inv_mul_cancel volume_Icc_two_pi_ne_zero volume_Icc_two_pi_ne_top]⟩

private instance instIsProbUnif01 : IsProbabilityMeasure unif01 := ⟨by
  rw [unif01, ProbabilityTheory.cond, Measure.smul_apply, Measure.restrict_apply_univ,
    volume_Icc_unit, inv_one, smul_eq_mul, mul_one]⟩

private lemma unif01_eq_restrict : unif01 = volume.restrict (Icc (0 : ℝ) 1) := by
  unfold unif01 ProbabilityTheory.cond
  rw [volume_Icc_unit, inv_one, one_smul]

private lemma unif01_eq_restrict_Ioo : unif01 = volume.restrict (Ioo (0 : ℝ) 1) := by
  rw [unif01_eq_restrict, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]

private lemma unif2pi_eq_smul_restrict :
    unif2pi = (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Icc (0 : ℝ) (2 * Real.pi)) := by
  unfold unif2pi ProbabilityTheory.cond
  rw [volume_Icc_two_pi]

private lemma unif2pi_eq_smul_restrict_Ico :
    unif2pi = (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Ico (0 : ℝ) (2 * Real.pi)) := by
  rw [unif2pi_eq_smul_restrict, Measure.restrict_congr_set Ico_ae_eq_Icc.symm]

private lemma unif2pi_eq_smul_restrict_Ioo :
    unif2pi = (ENNReal.ofReal (2 * Real.pi))⁻¹ • volume.restrict (Ioo (0 : ℝ) (2 * Real.pi)) := by
  rw [unif2pi_eq_smul_restrict, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]

private noncomputable def wrap2pi (x : ℝ) : ℝ :=
  x - (2 * Real.pi) * (⌊x / (2 * Real.pi)⌋ : ℝ)

private lemma measurable_wrap2pi : Measurable wrap2pi := by
  unfold wrap2pi
  fun_prop

private lemma wrap2pi_mem_Ico (x : ℝ) : wrap2pi x ∈ Ico (0 : ℝ) (2 * Real.pi) := by
  unfold wrap2pi
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hlo : (⌊x / (2 * Real.pi)⌋ : ℝ) ≤ x / (2 * Real.pi) := Int.floor_le _
  have hhi : x / (2 * Real.pi) < (⌊x / (2 * Real.pi)⌋ : ℝ) + 1 := Int.lt_floor_add_one _
  constructor
  · have := (le_div_iff₀ h2pi).mp hlo; linarith
  · have := (div_lt_iff₀ h2pi).mp hhi; linarith

private lemma cos_wrap2pi (x : ℝ) : Real.cos (wrap2pi x) = Real.cos x := by
  unfold wrap2pi
  have h := Real.cos_sub_int_mul_two_pi x ⌊x / (2 * Real.pi)⌋
  simpa [mul_comm] using h

private lemma sin_wrap2pi (x : ℝ) : Real.sin (wrap2pi x) = Real.sin x := by
  unfold wrap2pi
  have h := Real.sin_sub_int_mul_two_pi x ⌊x / (2 * Real.pi)⌋
  simpa [mul_comm] using h

private lemma wrap2pi_of_mem_Ico {x : ℝ} (hx : x ∈ Ico (0 : ℝ) (2 * Real.pi)) :
    wrap2pi x = x := by
  unfold wrap2pi
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have h0 : 0 ≤ x / (2 * Real.pi) := div_nonneg hx.1 h2pi.le
  have h1 : x / (2 * Real.pi) < 1 := (div_lt_one h2pi).mpr hx.2
  have hfl : ⌊x / (2 * Real.pi)⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨h0, h1⟩
  simp [hfl]

private lemma wrap2pi_add_int_mul (x : ℝ) (n : ℤ) :
    wrap2pi (x + (n : ℝ) * (2 * Real.pi)) = wrap2pi x := by
  unfold wrap2pi
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hdiv : (x + (n : ℝ) * (2 * Real.pi)) / (2 * Real.pi) = x / (2 * Real.pi) + n := by
    field_simp
  rw [hdiv, Int.floor_add_intCast, Int.cast_add]
  ring

private lemma wrap2pi_add_wrap2pi (x a : ℝ) :
    wrap2pi (x + a) = wrap2pi (x + wrap2pi a) := by
  have h : x + a = (x + wrap2pi a) + (⌊a / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi) := by
    unfold wrap2pi; ring
  conv_lhs => rw [h]
  exact wrap2pi_add_int_mul _ _

private lemma measurePreserving_wrap2pi_add (α : ℝ) :
    MeasurePreserving (fun x => wrap2pi (x + α)) unif2pi unif2pi := by
  have hmα : Measurable (fun x => wrap2pi (x + α)) :=
    measurable_wrap2pi.comp (measurable_id.add_const α)
  refine ⟨hmα, ?_⟩
  let a := wrap2pi α
  have hma : Measurable (fun x => wrap2pi (x + a)) :=
    measurable_wrap2pi.comp (measurable_id.add_const a)
  have ha : a ∈ Ico (0 : ℝ) (2 * Real.pi) := wrap2pi_mem_Ico α
  have hfun : (fun x => wrap2pi (x + α)) = (fun x => wrap2pi (x + a)) := by
    ext x; exact wrap2pi_add_wrap2pi x α
  rw [hfun, unif2pi_eq_smul_restrict_Ico, Measure.map_smul]
  congr 1
  ext s hs
  rw [Measure.map_apply hma hs]
  have hsplit : Ico (0 : ℝ) (2 * Real.pi) = Ico 0 (2 * Real.pi - a) ∪ Ico (2 * Real.pi - a) (2 * Real.pi) :=
    (Ico_union_Ico_eq_Ico (by linarith [ha.2]) (by linarith [ha.1])).symm
  have hdisj : Disjoint (Ico (0 : ℝ) (2 * Real.pi - a)) (Ico (2 * Real.pi - a) (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2, h2.1]
  have hsplit2 : Ico (0 : ℝ) (2 * Real.pi) = Ico 0 a ∪ Ico a (2 * Real.pi) :=
    (Ico_union_Ico_eq_Ico ha.1 ha.2.le).symm
  have hdisj2 : Disjoint (Ico (0 : ℝ) a) (Ico a (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2, h2.1]
  rw [Measure.restrict_apply (hma hs), Measure.restrict_apply hs]
  conv_lhs => rw [hsplit]
  conv_rhs => rw [hsplit2]
  rw [inter_union_distrib_left,
    measure_union (hdisj.mono inter_subset_right inter_subset_right)
      ((hma hs).inter measurableSet_Ico),
    inter_union_distrib_left,
    measure_union (hdisj2.mono inter_subset_right inter_subset_right)
      (hs.inter measurableSet_Ico)]
  have h1 : volume ((fun x => wrap2pi (x + a)) ⁻¹' s ∩ Ico 0 (2 * Real.pi - a)) =
      volume (s ∩ Ico a (2 * Real.pi)) := by
    have hpre : (fun x => wrap2pi (x + a)) ⁻¹' s ∩ Ico 0 (2 * Real.pi - a) =
        (fun x => x + a) ⁻¹' (s ∩ Ico a (2 * Real.pi)) := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_Ico]
      constructor
      · rintro ⟨hxs, hx0, hx1⟩
        have hxa : x + a ∈ Ico (0 : ℝ) (2 * Real.pi) := ⟨by linarith [ha.1], by linarith⟩
        rw [wrap2pi_of_mem_Ico hxa] at hxs
        exact ⟨hxs, by linarith, by linarith⟩
      · rintro ⟨hxs, hx0, hx1⟩
        have hxa : x + a ∈ Ico (0 : ℝ) (2 * Real.pi) := ⟨by linarith [ha.1], hx1⟩
        exact ⟨by rwa [wrap2pi_of_mem_Ico hxa], by linarith, by linarith⟩
    rw [hpre, ← Measure.map_apply (measurable_add_const a) (hs.inter measurableSet_Ico),
      (measurePreserving_add_right volume a).map_eq]
  have h2 : volume ((fun x => wrap2pi (x + a)) ⁻¹' s ∩ Ico (2 * Real.pi - a) (2 * Real.pi)) =
      volume (s ∩ Ico 0 a) := by
    have hpre : (fun x => wrap2pi (x + a)) ⁻¹' s ∩ Ico (2 * Real.pi - a) (2 * Real.pi) =
        (fun x => x + (a - 2 * Real.pi)) ⁻¹' (s ∩ Ico 0 a) := by
      ext x; simp only [mem_inter_iff, mem_preimage, mem_Ico]
      constructor
      · rintro ⟨hxs, hx0, hx1⟩
        have hshift : x + a = (x + (a - 2 * Real.pi)) + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
          push_cast; ring
        have hmem : x + (a - 2 * Real.pi) ∈ Ico (0 : ℝ) (2 * Real.pi) :=
          ⟨by linarith, by linarith [ha.2]⟩
        rw [hshift, wrap2pi_add_int_mul, wrap2pi_of_mem_Ico hmem] at hxs
        exact ⟨hxs, by linarith, by linarith⟩
      · rintro ⟨hxs, hx0, hx1⟩
        have hshift : x + a = (x + (a - 2 * Real.pi)) + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by
          push_cast; ring
        have hmem : x + (a - 2 * Real.pi) ∈ Ico (0 : ℝ) (2 * Real.pi) :=
          ⟨hx0, by linarith [ha.2]⟩
        refine ⟨?_, by linarith, by linarith⟩
        rw [hshift, wrap2pi_add_int_mul, wrap2pi_of_mem_Ico hmem]
        exact hxs
    rw [hpre, ← Measure.map_apply (measurable_add_const _) (hs.inter measurableSet_Ico),
      (measurePreserving_add_right volume (a - 2 * Real.pi)).map_eq]
  rw [h1, h2, add_comm]

private lemma integral_unif2pi (f : ℝ → ℝ) :
    ∫ θ, f θ ∂unif2pi = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), f θ := by
  rw [unif2pi_eq_smul_restrict, integral_smul_measure, smul_eq_mul,
    ENNReal.toReal_inv, ENNReal.toReal_ofReal (by positivity),
    Measure.restrict_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

private lemma integral_cos_unif2pi : ∫ θ, Real.cos θ ∂unif2pi = 0 := by
  rw [integral_unif2pi, integral_cos]
  simp [Real.sin_two_pi]

private lemma integral_sin_unif2pi : ∫ θ, Real.sin θ ∂unif2pi = 0 := by
  rw [integral_unif2pi, integral_sin]
  simp [Real.cos_two_pi]

private lemma integral_cos_sq_unif2pi : ∫ θ, (Real.cos θ) ^ 2 ∂unif2pi = 1 / 2 := by
  rw [integral_unif2pi]
  have h : ∫ θ in (0 : ℝ)..(2 * Real.pi), (Real.cos θ) ^ 2 = Real.pi := by
    have htrig : ∀ θ : ℝ, (Real.cos θ) ^ 2 = 1 / 2 + Real.cos (2 * θ) / 2 := fun θ => by
      have := Real.cos_two_mul θ; linarith
    simp_rw [htrig]
    have hi1 : IntervalIntegrable (fun _ : ℝ => (1 / 2 : ℝ)) volume 0 (2 * Real.pi) :=
      intervalIntegrable_const
    have hi2 : IntervalIntegrable (fun θ : ℝ => Real.cos (2 * θ) / 2) volume 0 (2 * Real.pi) :=
      (show Continuous (fun θ : ℝ => Real.cos (2 * θ) / 2) by fun_prop).intervalIntegrable _ _
    rw [intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_const, smul_eq_mul, intervalIntegral.integral_div]
    have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * θ) = 0 := by
      have := intervalIntegral.integral_comp_mul_left (f := Real.cos) (a := (0 : ℝ))
        (b := 2 * Real.pi) (c := (2 : ℝ)) (by norm_num)
      rw [this, integral_cos]
      have h4 : (2 : ℝ) * (2 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi := by push_cast; ring
      rw [h4, Real.sin_nat_mul_pi]
      simp
    rw [h2]; ring
  rw [h]; field_simp

private lemma integral_sin_sq_unif2pi : ∫ θ, (Real.sin θ) ^ 2 ∂unif2pi = 1 / 2 := by
  have hcos_int : Integrable (fun θ => (Real.cos θ) ^ 2) unif2pi :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.sin θ)])
  have hsin_int : Integrable (fun θ => (Real.sin θ) ^ 2) unif2pi :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.cos θ)])
  have hsum : ∫ θ, ((Real.cos θ) ^ 2 + (Real.sin θ) ^ 2) ∂unif2pi = 1 := by
    simp_rw [Real.cos_sq_add_sin_sq]; simp
  rw [integral_add hcos_int hsin_int, integral_cos_sq_unif2pi] at hsum
  linarith

private lemma integral_cos_mul_sin_unif2pi : ∫ θ, Real.cos θ * Real.sin θ ∂unif2pi = 0 := by
  rw [integral_unif2pi]
  have h : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.cos θ * Real.sin θ = 0 := by
    have htrig : ∀ θ : ℝ, Real.cos θ * Real.sin θ = Real.sin (2 * θ) / 2 := fun θ => by
      have := Real.sin_two_mul θ; linarith
    simp_rw [htrig]
    rw [intervalIntegral.integral_div]
    have h2 : ∫ θ in (0 : ℝ)..(2 * Real.pi), Real.sin (2 * θ) = 0 := by
      have := intervalIntegral.integral_comp_mul_left (f := Real.sin) (a := (0 : ℝ))
        (b := 2 * Real.pi) (c := (2 : ℝ)) (by norm_num)
      rw [this, integral_sin]
      have h4 : (2 : ℝ) * (2 * Real.pi) = ((4 : ℕ) : ℝ) * Real.pi := by push_cast; ring
      rw [h4, Real.cos_nat_mul_pi]
      simp; norm_num
    rw [h2, zero_div]
  rw [h, mul_zero]

private lemma lintegral_Ioo_neg_pi_pi_eq_Ioo_two_pi (g : ℝ → ℝ≥0∞)
    (hg_per : ∀ θ, g (wrap2pi θ) = g θ) :
    ∫⁻ θ in Ioo (-Real.pi) Real.pi, g θ = ∫⁻ θ in Ioo (0 : ℝ) (2 * Real.pi), g θ := by
  have h1 : (Ioo (-Real.pi) Real.pi : Set ℝ) =ᵐ[volume] (Ico (-Real.pi) 0 ∪ Ico 0 Real.pi : Set ℝ) := by
    have heq : Ico (-Real.pi) 0 ∪ Ico 0 Real.pi = Ico (-Real.pi) Real.pi :=
      Ico_union_Ico_eq_Ico (by linarith [Real.pi_pos]) Real.pi_pos.le
    rw [heq]
    exact Ioo_ae_eq_Ico
  have h2 : (Ioo (0 : ℝ) (2 * Real.pi) : Set ℝ) =ᵐ[volume] (Ico 0 Real.pi ∪ Ico Real.pi (2 * Real.pi) : Set ℝ) := by
    have heq : Ico (0 : ℝ) Real.pi ∪ Ico Real.pi (2 * Real.pi) = Ico 0 (2 * Real.pi) :=
      Ico_union_Ico_eq_Ico Real.pi_pos.le (by linarith [Real.pi_pos])
    rw [heq]
    exact Ioo_ae_eq_Ico
  have hd1 : Disjoint (Ico (-Real.pi) 0) (Ico 0 Real.pi) :=
    Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2, h2.1]
  have hd2 : Disjoint (Ico (0 : ℝ) Real.pi) (Ico Real.pi (2 * Real.pi)) :=
    Set.disjoint_left.mpr fun _ h1 h2 => by linarith [h1.2, h2.1]
  rw [Measure.restrict_congr_set h1, Measure.restrict_congr_set h2,
    lintegral_union measurableSet_Ico hd1,
    lintegral_union measurableSet_Ico hd2]
  have hshift : ∫⁻ θ in Ico (-Real.pi) 0, g θ = ∫⁻ θ in Ico Real.pi (2 * Real.pi), g θ := by
    have hcomp := lintegral_add_right_eq_self (μ := volume)
      (fun θ => (Ico Real.pi (2 * Real.pi)).indicator g θ) (2 * Real.pi)
    rw [lintegral_indicator measurableSet_Ico] at hcomp
    have hpre : ∀ θ, (Ico Real.pi (2 * Real.pi)).indicator g (θ + 2 * Real.pi) =
        (Ico (-Real.pi) 0).indicator g θ := by
      intro θ
      by_cases hθ : θ ∈ Ico (-Real.pi) 0
      · have hθ' : θ + 2 * Real.pi ∈ Ico Real.pi (2 * Real.pi) :=
          ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        rw [Set.indicator_of_mem hθ', Set.indicator_of_mem hθ, ← hg_per (θ + 2 * Real.pi)]
        have : θ + 2 * Real.pi = θ + ((1 : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
        rw [this, wrap2pi_add_int_mul, hg_per]
      · have hθ' : θ + 2 * Real.pi ∉ Ico Real.pi (2 * Real.pi) := fun h =>
          hθ ⟨by linarith [h.1], by linarith [h.2]⟩
        rw [Set.indicator_of_notMem hθ', Set.indicator_of_notMem hθ]
    simp_rw [hpre] at hcomp
    rw [lintegral_indicator measurableSet_Ico] at hcomp
    exact hcomp
  rw [hshift, add_comm]

private noncomputable def boxMuller (v α : ℝ) : ℝ × ℝ :=
  (Real.sqrt (-Real.log (1 - v)) * Real.cos α, Real.sqrt (-Real.log (1 - v)) * Real.sin α)

private lemma measurable_boxMuller : Measurable (fun p : ℝ × ℝ => boxMuller p.1 p.2) := by
  unfold boxMuller
  fun_prop

private lemma box_muller_law :
    (unif01.prod unif2pi).map (fun p : ℝ × ℝ => boxMuller p.1 p.2) =
      (gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0)) := by
  have hv_ne : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  have h2pi_inv_ne_top : (ENNReal.ofReal (2 * Real.pi))⁻¹ ≠ ∞ :=
    ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr (by positivity)))
  ext s hs
  rw [Measure.map_apply measurable_boxMuller hs]
  have hL : (unif01.prod unif2pi) ((fun p : ℝ × ℝ => boxMuller p.1 p.2) ⁻¹' s) =
      ∫⁻ p, s.indicator 1 (boxMuller p.1 p.2) ∂(unif01.prod unif2pi) := by
    rw [← lintegral_indicator_one (measurable_boxMuller hs)]
    refine lintegral_congr fun p => ?_
    by_cases hp : boxMuller p.1 p.2 ∈ s <;> simp [hp]
  have hR : ((gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0))) s =
      ∫⁻ z : ℝ × ℝ, ENNReal.ofReal ((Real.pi)⁻¹ * Real.exp (-(z.1 ^ 2 + z.2 ^ 2))) *
        s.indicator 1 z := by
    rw [gaussianReal_of_var_ne_zero 0 hv_ne, Measure.prod_apply hs]
    have hpdf_m : Measurable (gaussianPDF 0 (1 / 2 : ℝ≥0)) := measurable_gaussianPDF 0 (1 / 2)
    have hinner_m : Measurable (fun x : ℝ =>
        (volume.withDensity (gaussianPDF 0 (1 / 2 : ℝ≥0))) (Prod.mk x ⁻¹' s)) :=
      measurable_measure_prodMk_left hs
    rw [lintegral_withDensity_eq_lintegral_mul volume hpdf_m hinner_m]
    have hstep1 : ∫⁻ x : ℝ, (gaussianPDF 0 (1 / 2 : ℝ≥0) * fun x =>
          (volume.withDensity (gaussianPDF 0 (1 / 2 : ℝ≥0))) (Prod.mk x ⁻¹' s)) x =
        ∫⁻ x : ℝ, ∫⁻ y : ℝ,
          ENNReal.ofReal ((Real.pi)⁻¹ * Real.exp (-(x ^ 2 + y ^ 2))) * s.indicator 1 (x, y) := by
      refine lintegral_congr fun x => ?_
      simp only [Pi.mul_apply, withDensity_apply _ (measurable_prodMk_left hs),
        ← lintegral_indicator (measurable_prodMk_left hs)]
      rw [← lintegral_const_mul _ (hpdf_m.indicator (measurable_prodMk_left hs))]
      refine lintegral_congr fun y => ?_
      by_cases hxy : (x, y) ∈ s
      · have hy : y ∈ Prod.mk x ⁻¹' s := hxy
        simp only [Set.indicator_of_mem hxy, Set.indicator_of_mem hy, Pi.one_apply, mul_one, gaussianPDF]
        rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
        congr 1
        unfold gaussianPDFReal
        have hcoef : ((Real.sqrt (2 * Real.pi * ((1 / 2 : ℝ≥0) : ℝ)))⁻¹) *
            ((Real.sqrt (2 * Real.pi * ((1 / 2 : ℝ≥0) : ℝ)))⁻¹) = Real.pi⁻¹ := by
          have h1 : (2 : ℝ) * Real.pi * ((1 / 2 : ℝ≥0) : ℝ) = Real.pi := by push_cast; ring
          rw [h1, ← mul_inv, Real.mul_self_sqrt Real.pi_pos.le]
        have hexp : Real.exp (-(x - 0) ^ 2 / (2 * ((1 / 2 : ℝ≥0) : ℝ))) *
            Real.exp (-(y - 0) ^ 2 / (2 * ((1 / 2 : ℝ≥0) : ℝ))) =
            Real.exp (-(x ^ 2 + y ^ 2)) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        calc _ = ((Real.sqrt (2 * Real.pi * ((1 / 2 : ℝ≥0) : ℝ)))⁻¹ *
              (Real.sqrt (2 * Real.pi * ((1 / 2 : ℝ≥0) : ℝ)))⁻¹) *
              (Real.exp (-(x - 0) ^ 2 / (2 * ((1 / 2 : ℝ≥0) : ℝ))) *
               Real.exp (-(y - 0) ^ 2 / (2 * ((1 / 2 : ℝ≥0) : ℝ)))) := by ring
          _ = _ := by rw [hcoef, hexp]
      · have hy : y ∉ Prod.mk x ⁻¹' s := hxy
        simp [hxy, hy]
    rw [hstep1, Measure.volume_eq_prod, lintegral_prod]
    exact ((Measurable.ennreal_ofReal (by fun_prop)).mul (measurable_one.indicator hs)).aemeasurable
  rw [hL, hR]
  rw [← lintegral_comp_polarCoord_symm, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hmeas_lhs : AEMeasurable (fun p : ℝ × ℝ => s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (boxMuller p.1 p.2))
      (unif01.prod unif2pi) :=
    ((measurable_one.indicator hs).comp measurable_boxMuller).aemeasurable
  have hmeas_rhs : AEMeasurable
      (fun p : ℝ × ℝ =>
        ENNReal.ofReal p.1 •
          (ENNReal.ofReal ((Real.pi)⁻¹ * Real.exp (-((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2))) *
            s.indicator 1 (polarCoord.symm p)))
      ((volume.restrict (Ioi (0 : ℝ))).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    have hm_symm : Measurable (fun p : ℝ × ℝ => (polarCoord.symm p : ℝ × ℝ)) :=
      continuous_polarCoord_symm.measurable
    have hm_exp : Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal ((Real.pi)⁻¹ * Real.exp (-((polarCoord.symm p).1 ^ 2 + (polarCoord.symm p).2 ^ 2)))) :=
      Measurable.ennreal_ofReal (measurable_const.mul
        ((((measurable_fst.comp hm_symm).pow_const 2).add ((measurable_snd.comp hm_symm).pow_const 2)).neg.exp))
    have hm_ind : Measurable (fun p : ℝ × ℝ => s.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm p)) :=
      (measurable_one.indicator hs).comp hm_symm
    exact ((Measurable.ennreal_ofReal measurable_fst).smul (hm_exp.mul hm_ind)).aemeasurable
  rw [lintegral_prod _ hmeas_lhs, lintegral_prod _ hmeas_rhs]
  simp_rw [unif01_eq_restrict_Ioo, unif2pi_eq_smul_restrict_Ioo, lintegral_smul_measure,
    smul_eq_mul]
  rw [lintegral_const_mul' _ _ h2pi_inv_ne_top]
  let φ : ℝ → ℝ := fun r => 1 - Real.exp (-r ^ 2)
  have hφ_im : φ '' Ioi (0 : ℝ) = Ioo (0 : ℝ) 1 := by
    ext v; simp only [mem_image, mem_Ioi, mem_Ioo, φ]
    constructor
    · rintro ⟨r, hr, rfl⟩
      have h1 : Real.exp (-r ^ 2) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
      have h2 : 0 < Real.exp (-r ^ 2) := Real.exp_pos _
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨hv0, hv1⟩
      refine ⟨Real.sqrt (-Real.log (1 - v)), ?_, ?_⟩
      · exact Real.sqrt_pos.mpr (neg_pos.mpr (Real.log_neg (by linarith) (by linarith)))
      · rw [Real.sq_sqrt (neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))),
          neg_neg, Real.exp_log (by linarith)]; ring
  have hφ_inj : InjOn φ (Ioi (0 : ℝ)) := by
    intro r₁ hr₁ r₂ hr₂ h
    have h1 : Real.exp (-r₁ ^ 2) = Real.exp (-r₂ ^ 2) := by dsimp [φ] at h; linarith
    have h2 : r₁ ^ 2 = r₂ ^ 2 := by linarith [Real.exp_injective h1]
    exact (sq_eq_sq₀ (mem_Ioi.mp hr₁).le (mem_Ioi.mp hr₂).le).mp h2
  have hφ_deriv : ∀ r ∈ Ioi (0 : ℝ),
      HasDerivWithinAt φ (2 * r * Real.exp (-r ^ 2)) (Ioi 0) r := by
    intro r _
    have h1 : HasDerivAt (fun x : ℝ => -(x ^ 2)) (-(2 * r)) r :=
      hasDerivAt_eq (hasDerivAt_pow 2 r).neg (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one])
    have h2 : HasDerivAt φ (2 * r * Real.exp (-r ^ 2)) r :=
      hasDerivAt_eq (h1.exp.const_sub (1 : ℝ)) (by ring)
    exact h2.hasDerivWithinAt
  rw [← hφ_im, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hφ_deriv hφ_inj]
  rw [← lintegral_const_mul' _ _ h2pi_inv_ne_top]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  have hr0 : 0 < r := hr
  have hsqrt : Real.sqrt (-Real.log (1 - φ r)) = r := by
    dsimp [φ]
    rw [show 1 - (1 - Real.exp (-r ^ 2)) = Real.exp (-r ^ 2) by ring,
      Real.log_exp, neg_neg, Real.sqrt_sq hr0.le]
  have hbm : ∀ α, boxMuller (φ r) α = polarCoord.symm (r, α) := fun α => by
    simp only [boxMuller, hsqrt, polarCoord_symm_apply]
  simp_rw [hbm]
  rw [← lintegral_Ioo_neg_pi_pi_eq_Ioo_two_pi _ (fun θ => by
    simp only [polarCoord_symm_apply, cos_wrap2pi, sin_wrap2pi]), ← mul_assoc]
  rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top h2pi_inv_ne_top ENNReal.ofReal_ne_top)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun θ _ => ?_
  simp only [polarCoord_symm_apply]
  have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    nlinarith [Real.cos_sq_add_sin_sq θ]
  rw [hsq, abs_of_pos (by positivity : 0 < 2 * r * Real.exp (-r ^ 2)), ← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hr0.le]
  congr 1; field_simp

-- ============================================================================
-- Section 2: Universal 1D Randomized Quantile Coupling
-- ============================================================================

private noncomputable def cdfAt {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (R : X → ℝ) (t : ℝ) : ℝ :=
  (μ {x | R x ≤ t}).toReal

private noncomputable def cdfLeft {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (R : X → ℝ) (t : ℝ) : ℝ :=
  (μ {x | R x < t}).toReal

private lemma cdfAt_mono {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (R : X → ℝ) : Monotone (cdfAt μ R) := fun _ _ hab =>
  ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun _ hx => le_trans hx hab)

private lemma cdfLeft_mono {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (R : X → ℝ) : Monotone (cdfLeft μ R) := fun _ _ hab =>
  ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun _ hx => lt_of_lt_of_le hx hab)

private lemma cdfLeft_le_cdfAt {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (R : X → ℝ) (t : ℝ) : cdfLeft μ R t ≤ cdfAt μ R t :=
  ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun _ (h : R _ < t) => le_of_lt h)

private lemma cdfAt_bounds {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (R : X → ℝ) (t : ℝ) : 0 ≤ cdfAt μ R t ∧ cdfAt μ R t ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one⟩

private lemma cdfLeft_bounds {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (R : X → ℝ) (t : ℝ) : 0 ≤ cdfLeft μ R t ∧ cdfLeft μ R t ≤ 1 :=
  ⟨ENNReal.toReal_nonneg, by
    rw [← ENNReal.toReal_one]
    exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one⟩

private lemma cdfAt_tendsto_one {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (R : X → ℝ) :
    Tendsto (fun n : ℕ => cdfAt μ R (n : ℝ)) atTop (𝓝 1) := by
  have h1 : Tendsto (fun n : ℕ => μ {x | R x ≤ (n : ℝ)}) atTop
      (𝓝 (μ (⋃ n : ℕ, {x | R x ≤ (n : ℝ)}))) :=
    tendsto_measure_iUnion_atTop (fun a b hab _ (hx : R _ ≤ (a : ℝ)) =>
      le_trans hx (by exact_mod_cast hab))
  have hunion : (⋃ n : ℕ, {x | R x ≤ (n : ℝ)}) = Set.univ := by
    ext x; simp only [mem_iUnion, mem_ofPred_eq, mem_univ, iff_true]
    exact exists_nat_ge (R x)
  rw [hunion, measure_univ] at h1
  have hc := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp h1
  simpa [cdfAt, Function.comp_def] using hc

private lemma cdfAt_tendsto_zero {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (R : X → ℝ) (hR : Measurable R) :
    Tendsto (fun n : ℕ => cdfAt μ R (-(n : ℝ))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => μ {x | R x ≤ -(n : ℝ)}) atTop
      (𝓝 (μ (⋂ n : ℕ, {x | R x ≤ -(n : ℝ)}))) :=
    tendsto_measure_iInter_atTop
      (fun n => (measurableSet_le hR measurable_const).nullMeasurableSet)
      (fun a b hab _ (hx : R _ ≤ -(b : ℝ)) => by
        have hle : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
        show R _ ≤ -(a : ℝ); linarith)
      ⟨0, measure_ne_top μ _⟩
  have hinter : (⋂ n : ℕ, {x | R x ≤ -(n : ℝ)}) = ∅ := by
    ext x; simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false]
    intro h
    obtain ⟨n, hn⟩ := exists_nat_gt (-R x)
    linarith [h n]
  rw [hinter, measure_empty] at h1
  have hc := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
  simpa [cdfAt, Function.comp_def] using hc

private lemma cdfAt_right_cont {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (R : X → ℝ) (hR : Measurable R) (t : ℝ) :
    Tendsto (fun n : ℕ => cdfAt μ R (t + 1 / ((n : ℝ) + 1))) atTop (𝓝 (cdfAt μ R t)) := by
  have h1 : Tendsto (fun n : ℕ => μ {x | R x ≤ t + 1 / ((n : ℝ) + 1)}) atTop
      (𝓝 (μ (⋂ n : ℕ, {x | R x ≤ t + 1 / ((n : ℝ) + 1)}))) :=
    tendsto_measure_iInter_atTop
      (fun n => (measurableSet_le hR measurable_const).nullMeasurableSet)
      (fun a b hab _ (hx : R _ ≤ t + 1 / ((b : ℝ) + 1)) => by
        have hle : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
        have hdiv : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hle
        show R _ ≤ t + 1 / ((a : ℝ) + 1); linarith)
      ⟨0, measure_ne_top μ _⟩
  have hinter : (⋂ n : ℕ, {x | R x ≤ t + 1 / ((n : ℝ) + 1)}) = {x | R x ≤ t} := by
    ext x; simp only [mem_iInter, mem_ofPred_eq]
    constructor
    · intro h
      by_contra hlt
      push Not at hlt
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (R x - t))
      have hpos : 0 < R x - t := sub_pos.mpr hlt
      have hlt2 : 1 / ((n : ℝ) + 1) < R x - t := by
        rw [div_lt_iff₀ (by positivity)]
        have hgt : 1 < (R x - t) * (n : ℝ) := by
          have := (div_lt_iff₀ hpos).mp hn; linarith
        nlinarith
      linarith [h n]
    · intro h n; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  rw [hinter] at h1
  exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp h1

private lemma cdfLeft_eq_tendsto {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (R : X → ℝ) (t : ℝ) :
    Tendsto (fun n : ℕ => cdfAt μ R (t - 1 / ((n : ℝ) + 1))) atTop (𝓝 (cdfLeft μ R t)) := by
  have h1 : Tendsto (fun n : ℕ => μ {x | R x ≤ t - 1 / ((n : ℝ) + 1)}) atTop
      (𝓝 (μ (⋃ n : ℕ, {x | R x ≤ t - 1 / ((n : ℝ) + 1)}))) :=
    tendsto_measure_iUnion_atTop (fun a b hab _ (hx : R _ ≤ t - 1 / ((a : ℝ) + 1)) => by
      have hle : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hab 1
      have hdiv : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hle
      show R _ ≤ t - 1 / ((b : ℝ) + 1); linarith)
  have hunion : (⋃ n : ℕ, {x | R x ≤ t - 1 / ((n : ℝ) + 1)}) = {x | R x < t} := by
    ext x; simp only [mem_iUnion, mem_ofPred_eq]
    constructor
    · rintro ⟨n, hn⟩; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    · intro hlt
      have hpos : 0 < t - R x := sub_pos.mpr hlt
      obtain ⟨n, hn⟩ := exists_nat_gt (1 / (t - R x))
      refine ⟨n, ?_⟩
      have hlt2 : 1 / ((n : ℝ) + 1) < t - R x := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ hpos).mp hn; nlinarith
      linarith
  rw [hunion] at h1
  exact (ENNReal.continuousAt_toReal (measure_ne_top μ _)).tendsto.comp h1

private noncomputable def randQuantile {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (R : X → ℝ) (p : X × ℝ) : ℝ :=
  cdfLeft μ R (R p.1) + p.2 * (cdfAt μ R (R p.1) - cdfLeft μ R (R p.1))

private lemma measurable_randQuantile {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (R : X → ℝ) (hR : Measurable R) :
    Measurable (randQuantile μ R) := by
  unfold randQuantile
  have h1 : Measurable (cdfLeft μ R) := (cdfLeft_mono μ R).measurable
  have h2 : Measurable (cdfAt μ R) := (cdfAt_mono μ R).measurable
  exact (h1.comp (hR.comp measurable_fst)).add
    (measurable_snd.mul ((h2.comp (hR.comp measurable_fst)).sub (h1.comp (hR.comp measurable_fst))))

private lemma unif01_Iic (b : ℝ) :
    unif01 (Iic b) = ENNReal.ofReal (max 0 (min 1 b)) := by
  have hinter : Iic b ∩ Icc (0 : ℝ) 1 = Icc 0 (min 1 b) := by
    ext x; simp only [mem_inter_iff, mem_Iic, mem_Icc, le_min_iff]; tauto
  rw [unif01_eq_restrict, Measure.restrict_apply measurableSet_Iic, hinter, Real.volume_Icc]
  by_cases h0 : b ≤ 0
  · rw [min_eq_right (by linarith), max_eq_left h0, sub_zero, ENNReal.ofReal_of_nonpos h0,
      ENNReal.ofReal_zero]
  · push Not at h0
    by_cases h1 : b ≤ 1
    · rw [min_eq_right h1, sub_zero, max_eq_right h0.le]
    · push Not at h1
      rw [min_eq_left h1.le, sub_zero, max_eq_right zero_le_one]

private lemma ext_of_Iic_prob {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    (h : ∀ a, μ (Iic a) = ν (Iic a)) : μ = ν :=
  Measure.ext_of_Iic μ ν h

private lemma randomized_cdf_Iic_of_Ioo {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (R : X → ℝ) (hR : Measurable R)
    {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    (μ.prod unif01) (randQuantile μ R ⁻¹' Iic a) = ENNReal.ofReal a := by
  have hmV := measurable_randQuantile μ R hR
  let A : Set ℝ := {t | a ≤ cdfAt μ R t}
  have hA_ne : A.Nonempty := by
    have h1 := (tendsto_order.mp (cdfAt_tendsto_one μ R)).1 a ha1
    obtain ⟨N, hN⟩ := h1.exists
    exact ⟨(N : ℝ), le_of_lt hN⟩
  have hA_bdd : BddBelow A := by
    have h0 := (tendsto_order.mp (cdfAt_tendsto_zero μ R hR)).2 a ha0
    obtain ⟨N, hN⟩ := h0.exists
    refine ⟨-(N : ℝ), fun t (ht : a ≤ cdfAt μ R t) => ?_⟩
    by_contra hlt
    push Not at hlt
    have := cdfAt_mono μ R hlt.le
    linarith [ht, hN]
  let t₀ : ℝ := sInf A
  have ht₀_ge : a ≤ cdfAt μ R t₀ := by
    have hseq : ∀ n : ℕ, a ≤ cdfAt μ R (t₀ + 1 / ((n : ℝ) + 1)) := by
      intro n
      have hlt : t₀ < t₀ + 1 / ((n : ℝ) + 1) := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      obtain ⟨t, htA, htt⟩ := exists_lt_of_csInf_lt hA_ne hlt
      exact le_trans htA (cdfAt_mono μ R htt.le)
    exact ge_of_tendsto (cdfAt_right_cont μ R hR t₀) (Eventually.of_forall hseq)
  have ht₀_le : cdfLeft μ R t₀ ≤ a := by
    have hseq : ∀ n : ℕ, cdfAt μ R (t₀ - 1 / ((n : ℝ) + 1)) ≤ a := by
      intro n
      have hlt : t₀ - 1 / ((n : ℝ) + 1) < t₀ := by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
      have hnot : t₀ - 1 / ((n : ℝ) + 1) ∉ A := fun hm => not_lt_of_ge (csInf_le hA_bdd hm) hlt
      exact le_of_not_ge hnot
    exact le_of_tendsto (cdfLeft_eq_tendsto μ R t₀) (Eventually.of_forall hseq)
  -- Measure of plateau S = {x | t₀ < R x ∧ cdfAt μ R (R x) ≤ a} is 0
  let S : Set X := {x | t₀ < R x ∧ cdfAt μ R (R x) ≤ a}
  have hS_zero : μ S = 0 := by
    by_cases hSne : S.Nonempty
    · have hbdd : BddAbove (R '' S) := by
        have h1 := (tendsto_order.mp (cdfAt_tendsto_one μ R)).1 a ha1
        obtain ⟨N, hN⟩ := h1.exists
        refine ⟨(N : ℝ), ?_⟩
        rintro _ ⟨x, hx, rfl⟩
        by_contra hgt
        push Not at hgt
        linarith [hx.2, cdfAt_mono μ R hgt.le]
      let t₁ : ℝ := sSup (R '' S)
      have hlt_le : cdfLeft μ R t₁ ≤ a := by
        have hseq : ∀ n : ℕ, cdfAt μ R (t₁ - 1 / ((n : ℝ) + 1)) ≤ a := by
          intro n
          have hlt : t₁ - 1 / ((n : ℝ) + 1) < t₁ := by
            linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
          obtain ⟨y, ⟨x, hxS, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (hSne.image R) hlt
          exact le_trans (cdfAt_mono μ R hy.le) hxS.2
        exact le_of_tendsto (cdfLeft_eq_tendsto μ R t₁) (Eventually.of_forall hseq)
      have hsub : S ⊆ {x | t₀ < R x ∧ R x < t₁} ∪ (S ∩ {x | R x = t₁}) := by
        intro x hx
        have hle : R x ≤ t₁ := le_csSup hbdd ⟨x, hx, rfl⟩
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact Or.inl ⟨hx.1, hlt⟩
        · exact Or.inr ⟨hx, heq⟩
      have hm1 : μ {x | t₀ < R x ∧ R x < t₁} = 0 := by
        have hdiff : {x | t₀ < R x ∧ R x < t₁} = {x | R x < t₁} \ {x | R x ≤ t₀} := by
          ext x; simp only [Set.mem_sdiff, mem_ofPred_eq, not_le]; tauto
        rw [hdiff]
        by_cases h10 : t₀ < t₁
        · have hinc : {x | R x ≤ t₀} ⊆ {x | R x < t₁} := fun x (hx : R x ≤ t₀) => lt_of_le_of_lt hx h10
          rw [measure_sdiff hinc (measurableSet_le hR measurable_const).nullMeasurableSet (measure_ne_top μ _)]
          have hle_m : μ {x | R x < t₁} ≤ μ {x | R x ≤ t₀} := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ {x | R x < t₁}),
              ← ENNReal.ofReal_toReal (measure_ne_top μ {x | R x ≤ t₀})]
            exact ENNReal.ofReal_le_ofReal (le_trans hlt_le ht₀_ge)
          exact tsub_eq_zero_of_le hle_m
        · have hemp : {x | R x < t₁} \ {x | R x ≤ t₀} = ∅ := by
            ext x; simp only [Set.mem_sdiff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_not]
            intro hlt; linarith
          rw [hemp, measure_empty]
      have hm2 : μ (S ∩ {x | R x = t₁}) = 0 := by
        by_cases hne2 : (S ∩ {x | R x = t₁}).Nonempty
        · obtain ⟨x₀, hx₀S, hx₀eq⟩ := hne2
          have h10 : t₀ < t₁ := hx₀eq ▸ hx₀S.1
          have hcdf_eq : cdfAt μ R t₁ ≤ a := hx₀eq ▸ hx₀S.2
          have hcdf_ge : a ≤ cdfLeft μ R t₁ := by
            refine le_trans ht₀_ge ?_
            exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun y (hy : R y ≤ t₀) => lt_of_le_of_lt hy h10)
          have hsub2 : S ∩ {x | R x = t₁} ⊆ {x | R x ≤ t₁} \ {x | R x < t₁} := by
            intro x ⟨_, (heq : R x = t₁)⟩; exact ⟨le_of_eq heq, not_lt_of_ge (le_of_eq heq.symm)⟩
          refine measure_mono_null hsub2 ?_
          have hinc2 : {x | R x < t₁} ⊆ {x | R x ≤ t₁} := fun _ (h : R _ < t₁) => le_of_lt h
          rw [measure_sdiff hinc2 (measurableSet_lt hR measurable_const).nullMeasurableSet
            (measure_ne_top μ _)]
          have hle_m : μ {x | R x ≤ t₁} ≤ μ {x | R x < t₁} := by
            rw [← ENNReal.ofReal_toReal (measure_ne_top μ {x | R x ≤ t₁}),
              ← ENNReal.ofReal_toReal (measure_ne_top μ {x | R x < t₁})]
            exact ENNReal.ofReal_le_ofReal (le_trans hcdf_eq hcdf_ge)
          exact tsub_eq_zero_of_le hle_m
        · rw [Set.not_nonempty_iff_eq_empty.mp hne2, measure_empty]
      exact measure_mono_null hsub (measure_union_null hm1 hm2)
    · rw [Set.not_nonempty_iff_eq_empty.mp hSne, measure_empty]
  let E₀ : Set X := if cdfLeft μ R t₀ < cdfAt μ R t₀ then ∅ else {x | R x = t₀}
  have hE₀_zero : μ E₀ = 0 := by
    dsimp only [E₀]
    split_ifs with hgap
    · exact measure_empty
    · have hle : cdfAt μ R t₀ ≤ cdfLeft μ R t₀ := le_of_not_gt hgap
      have hsub2 : {x | R x = t₀} ⊆ {x | R x ≤ t₀} \ {x | R x < t₀} := fun x (hx : R x = t₀) =>
        ⟨le_of_eq hx, not_lt_of_ge (le_of_eq hx.symm)⟩
      refine measure_mono_null hsub2 ?_
      have hinc2 : {x | R x < t₀} ⊆ {x | R x ≤ t₀} := fun _ (h : R _ < t₀) => le_of_lt h
      rw [measure_sdiff hinc2 (measurableSet_lt hR measurable_const).nullMeasurableSet
        (measure_ne_top μ _)]
      have hle_m : μ {x | R x ≤ t₀} ≤ μ {x | R x < t₀} := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ {x | R x ≤ t₀}),
          ← ENNReal.ofReal_toReal (measure_ne_top μ {x | R x < t₀})]
        exact ENNReal.ofReal_le_ofReal hle
      exact tsub_eq_zero_of_le hle_m
  -- Evaluate the product measure via Tonelli
  rw [Measure.prod_apply (hmV measurableSet_Iic)]
  let f : X → ℝ≥0∞ := fun x => unif01 (Prod.mk x ⁻¹' (randQuantile μ R ⁻¹' Iic a))
  let p_eq : ℝ≥0∞ :=
    if cdfLeft μ R t₀ < cdfAt μ R t₀ then
      ENNReal.ofReal ((a - cdfLeft μ R t₀) / (cdfAt μ R t₀ - cdfLeft μ R t₀))
    else 0
  let g : X → ℝ≥0∞ := fun x =>
    ({x | R x < t₀}).indicator (fun _ => (1 : ℝ≥0∞)) x +
    ({x | R x = t₀}).indicator (fun _ => p_eq) x
  have hfg : f =ᵐ[μ] g := by
    have hnotSE : ∀ᵐ x ∂μ, x ∉ S ∪ E₀ := by
      rw [ae_iff]
      have hset : {x | ¬x ∉ S ∪ E₀} = S ∪ E₀ := by ext x; simp only [mem_ofPred_eq, not_not]
      rw [hset]
      exact measure_union_null hS_zero hE₀_zero
    filter_upwards [hnotSE] with x hxSE
    have hxS : x ∉ S := fun h => hxSE (Or.inl h)
    have hxE : x ∉ E₀ := fun h => hxSE (Or.inr h)
    dsimp only [f, g]
    by_cases hlt : R x < t₀
    · have hne : R x ≠ t₀ := ne_of_lt hlt
      rw [Set.indicator_of_mem (show x ∈ {y | R y < t₀} from hlt),
        Set.indicator_of_notMem (show x ∉ {y | R y = t₀} from hne), add_zero]
      have hcdf_lt : cdfAt μ R (R x) < a := by
        by_contra hge; push Not at hge
        exact not_lt_of_ge (csInf_le hA_bdd hge) hlt
      have hpre : Icc (0 : ℝ) 1 ⊆ Prod.mk x ⁻¹' (randQuantile μ R ⁻¹' Iic a) := by
        intro u hu
        show randQuantile μ R (x, u) ≤ a
        unfold randQuantile
        have hd : 0 ≤ cdfAt μ R (R x) - cdfLeft μ R (R x) :=
          sub_nonneg.mpr (cdfLeft_le_cdfAt μ R (R x))
        nlinarith [hu.1, hu.2]
      rw [unif01_eq_restrict, Measure.restrict_apply (measurable_prodMk_left (hmV measurableSet_Iic)),
        inter_eq_right.mpr hpre, volume_Icc_unit]
    · rw [Set.indicator_of_notMem (show x ∉ {y | R y < t₀} from hlt), zero_add]
      by_cases heq : R x = t₀
      · rw [Set.indicator_of_mem (show x ∈ {y | R y = t₀} from heq)]
        have hgap : cdfLeft μ R t₀ < cdfAt μ R t₀ := by
          by_contra hng
          exact hxE (by simp [E₀, hng, heq])
        simp only [p_eq, if_pos hgap]
        have hpos : 0 < cdfAt μ R t₀ - cdfLeft μ R t₀ := sub_pos.mpr hgap
        let b := (a - cdfLeft μ R t₀) / (cdfAt μ R t₀ - cdfLeft μ R t₀)
        have hb0 : 0 ≤ b := div_nonneg (sub_nonneg.mpr ht₀_le) hpos.le
        have hb1 : b ≤ 1 := (div_le_one hpos).mpr (by linarith)
        have hpre : Prod.mk x ⁻¹' (randQuantile μ R ⁻¹' Iic a) = Iic b := by
          ext u; simp only [mem_preimage, mem_Iic, randQuantile, heq, b]
          rw [le_div_iff₀ hpos]; constructor <;> intro h <;> linarith
        rw [hpre, unif01_Iic, min_eq_right hb1, max_eq_right hb0]
      · rw [Set.indicator_of_notMem (show x ∉ {y | R y = t₀} from heq)]
        have hgt : t₀ < R x := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
        have hcdf_gt : a < cdfAt μ R (R x) := by
          by_contra hle; push Not at hle
          exact hxS ⟨hgt, hle⟩
        have hleft_ge : a ≤ cdfLeft μ R (R x) := by
          refine le_trans ht₀_ge ?_
          exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono fun y (hy : R y ≤ t₀) => lt_of_le_of_lt hy hgt)
        have hsub0 : Prod.mk x ⁻¹' (randQuantile μ R ⁻¹' Iic a) ∩ Ioo (0 : ℝ) 1 = ∅ := by
          ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Ioo, mem_empty_iff_false,
            iff_false, not_and]
          intro hle hu0 hu1
          have h1 : 0 < cdfAt μ R (R x) - cdfLeft μ R (R x) ∨ a < cdfLeft μ R (R x) := by
            by_cases he : cdfLeft μ R (R x) = a
            · left; linarith
            · right; exact lt_of_le_of_ne hleft_ge (Ne.symm he)
          unfold randQuantile at hle
          rcases h1 with hpos | hstr
          · nlinarith
          · have hd : 0 ≤ cdfAt μ R (R x) - cdfLeft μ R (R x) :=
              sub_nonneg.mpr (cdfLeft_le_cdfAt μ R (R x))
            nlinarith
        rw [unif01_eq_restrict_Ioo, Measure.restrict_apply (measurable_prodMk_left (hmV measurableSet_Iic)),
          hsub0, measure_empty]
  rw [lintegral_congr_ae hfg]
  have hm1 : Measurable (({x | R x < t₀}).indicator (fun _ => (1 : ℝ≥0∞))) :=
    measurable_const.indicator (measurableSet_lt hR measurable_const)
  rw [lintegral_add_left hm1, lintegral_indicator_const (measurableSet_lt hR measurable_const),
    lintegral_indicator_const (measurableSet_eq_fun hR measurable_const), one_mul]
  have heq_m : μ {x | R x = t₀} = ENNReal.ofReal (cdfAt μ R t₀ - cdfLeft μ R t₀) := by
    have hdiff : {x | R x = t₀} = {x | R x ≤ t₀} \ {x | R x < t₀} := by
      ext x; simp only [Set.mem_sdiff, mem_ofPred_eq, not_lt]
      exact ⟨fun h => ⟨h.le, h.ge⟩, fun h => le_antisymm h.1 h.2⟩
    have hinc : {x | R x < t₀} ⊆ {x | R x ≤ t₀} := fun _ (h : R _ < t₀) => le_of_lt h
    rw [hdiff, measure_sdiff hinc (measurableSet_lt hR measurable_const).nullMeasurableSet
      (measure_ne_top μ _),
      ENNReal.ofReal_sub _ (cdfLeft_bounds μ R t₀).1]
    dsimp only [cdfAt, cdfLeft]
    rw [ENNReal.ofReal_toReal (measure_ne_top μ _), ENNReal.ofReal_toReal (measure_ne_top μ _)]
  have hlt_m : μ {x | R x < t₀} = ENNReal.ofReal (cdfLeft μ R t₀) := by
    rw [cdfLeft, ENNReal.ofReal_toReal (measure_ne_top μ _)]
  rw [hlt_m, heq_m]
  dsimp only [p_eq]
  split_ifs with hgap
  · have hpos : 0 < cdfAt μ R t₀ - cdfLeft μ R t₀ := sub_pos.mpr hgap
    rw [← ENNReal.ofReal_mul (div_nonneg (sub_nonneg.mpr ht₀_le) hpos.le),
      div_mul_cancel₀ _ hpos.ne',
      ← ENNReal.ofReal_add (cdfLeft_bounds μ R t₀).1 (sub_nonneg.mpr ht₀_le)]
    ring_nf
  · have hle : cdfAt μ R t₀ ≤ cdfLeft μ R t₀ := le_of_not_gt hgap
    have heq_a : cdfLeft μ R t₀ = a := by linarith
    rw [zero_mul, add_zero, heq_a]

private lemma randomized_cdf_uniform {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] (R : X → ℝ) (hR : Measurable R) :
    (μ.prod unif01).map (randQuantile μ R) = unif01 := by
  have hmV := measurable_randQuantile μ R hR
  have hprob : IsProbabilityMeasure ((μ.prod unif01).map (randQuantile μ R)) :=
    Measure.isProbabilityMeasure_map hmV.aemeasurable
  refine @ext_of_Iic_prob _ _ hprob fun a => ?_
  rw [Measure.map_apply hmV measurableSet_Iic, unif01_Iic a]
  by_cases ha0 : a < 0
  · rw [min_eq_right (by linarith), max_eq_left ha0.le, ENNReal.ofReal_zero]
    rw [Measure.prod_apply (hmV measurableSet_Iic)]
    refine (lintegral_eq_zero_iff (measurable_measure_prodMk_left (hmV measurableSet_Iic))).mpr
      (ae_of_all _ fun x => ?_)
    have hsub : Prod.mk x ⁻¹' (randQuantile μ R ⁻¹' Iic a) ∩ Icc (0 : ℝ) 1 = ∅ := by
      ext u; simp only [mem_inter_iff, mem_preimage, mem_Iic, mem_Icc, mem_empty_iff_false,
        iff_false, not_and]
      intro hle hu0 hu1
      have h1 : 0 ≤ cdfLeft μ R (R x) := (cdfLeft_bounds μ R (R x)).1
      have h2 : 0 ≤ cdfAt μ R (R x) - cdfLeft μ R (R x) :=
        sub_nonneg.mpr (cdfLeft_le_cdfAt μ R (R x))
      unfold randQuantile at hle; nlinarith
    show unif01 (Prod.mk x ⁻¹' (randQuantile μ R ⁻¹' Iic a)) = 0
    rw [unif01_eq_restrict, Measure.restrict_apply (measurable_prodMk_left (hmV measurableSet_Iic)),
      hsub, measure_empty]
  · push Not at ha0
    by_cases ha1 : 1 ≤ a
    · rw [min_eq_left ha1, max_eq_right zero_le_one, ENNReal.ofReal_one]
      have hsub : (Set.univ : Set X) ×ˢ Icc (0 : ℝ) 1 ⊆ randQuantile μ R ⁻¹' Iic a := by
        rintro ⟨x, u⟩ ⟨_, hu⟩
        show randQuantile μ R (x, u) ≤ a
        unfold randQuantile
        have h1 : cdfAt μ R (R x) ≤ 1 := (cdfAt_bounds μ R (R x)).2
        have h2 : 0 ≤ cdfAt μ R (R x) - cdfLeft μ R (R x) :=
          sub_nonneg.mpr (cdfLeft_le_cdfAt μ R (R x))
        nlinarith [hu.1, hu.2]
      have hge : 1 ≤ (μ.prod unif01) (randQuantile μ R ⁻¹' Iic a) := by
        calc (1 : ℝ≥0∞) = μ univ * unif01 (Icc 0 1) := by
              rw [measure_univ, one_mul, unif01_eq_restrict,
                Measure.restrict_apply measurableSet_Icc, inter_self, volume_Icc_unit]
          _ = (μ.prod unif01) (univ ×ˢ Icc 0 1) := (Measure.prod_prod _ _).symm
          _ ≤ (μ.prod unif01) (randQuantile μ R ⁻¹' Iic a) := measure_mono hsub
      exact le_antisymm prob_le_one hge
    · push Not at ha1
      by_cases hpos : 0 < a
      · rw [min_eq_right ha1.le, max_eq_right ha0]
        exact randomized_cdf_Iic_of_Ioo μ R hR hpos ha1
      · have haeq : a = 0 := le_antisymm (le_of_not_gt hpos) ha0
        subst haeq
        rw [min_eq_right zero_le_one, max_eq_right le_rfl, ENNReal.ofReal_zero]
        have h1 : Tendsto (fun n : ℕ => (μ.prod unif01) (randQuantile μ R ⁻¹' Iic (1 / ((n : ℝ) + 2))))
            atTop (𝓝 ((μ.prod unif01) (⋂ n : ℕ, randQuantile μ R ⁻¹' Iic (1 / ((n : ℝ) + 2))))) :=
          tendsto_measure_iInter_atTop
            (fun n => (hmV measurableSet_Iic).nullMeasurableSet)
            (fun m n hmn p (hp : randQuantile μ R p ≤ 1 / ((n : ℝ) + 2)) => by
              have hle : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hmn 2
              exact le_trans hp (one_div_le_one_div_of_le (by positivity) hle))
            ⟨0, measure_ne_top _ _⟩
        have hinter : (⋂ n : ℕ, randQuantile μ R ⁻¹' Iic (1 / ((n : ℝ) + 2))) =
            randQuantile μ R ⁻¹' Iic 0 := by
          ext p; simp only [mem_iInter, mem_preimage, mem_Iic]
          constructor
          · intro h
            by_contra hgt; push Not at hgt
            obtain ⟨n, hn⟩ := exists_nat_gt (1 / randQuantile μ R p)
            have hlt2 : 1 / ((n : ℝ) + 2) < randQuantile μ R p := by
              rw [div_lt_iff₀ (by positivity)]
              have := (div_lt_iff₀ hgt).mp hn; nlinarith
            linarith [h n]
          · intro h n; linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 2) by positivity]
        rw [hinter] at h1
        have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 2))) atTop (𝓝 0) := by
          have ht : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) := by
            have hc := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
            refine hc.congr fun n => ?_
            simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring
          have hc2 := (ENNReal.continuous_ofReal.tendsto 0).comp ht
          simpa [ENNReal.ofReal_zero, Function.comp_def] using hc2
        have heq_fn : (fun n : ℕ => (μ.prod unif01) (randQuantile μ R ⁻¹' Iic (1 / ((n : ℝ) + 2)))) =
            (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 2))) := by
          ext n
          exact randomized_cdf_Iic_of_Ioo μ R hR (by positivity)
            (by rw [div_lt_one (by positivity)]; linarith)
        rw [heq_fn] at h1
        exact tendsto_nhds_unique h1 h2

-- ============================================================================
-- Section 3: Explicit C^3 bump, 1D Taylor, Sub-Gaussian, Lindeberg, L2 coupling
-- ============================================================================

private noncomputable def bump (u : ℝ) : ℝ :=
  if u ≤ 0 then 1 else if 1 ≤ u then 0 else
    1 - 35 * u ^ 4 + 84 * u ^ 5 - 70 * u ^ 6 + 20 * u ^ 7

private noncomputable def bump1 (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 0 else
    -140 * u ^ 3 + 420 * u ^ 4 - 420 * u ^ 5 + 140 * u ^ 6

private noncomputable def bump2 (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 0 else
    -420 * u ^ 2 + 1680 * u ^ 3 - 2100 * u ^ 4 + 840 * u ^ 5

private noncomputable def bump3 (u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else if 1 ≤ u then 0 else
    -840 * u + 5040 * u ^ 2 - 8400 * u ^ 3 + 4200 * u ^ 4

private lemma hasDerivAt_of_piecewise_poly (f f' p p' : ℝ → ℝ) (c₀ c₁ : ℝ)
    (hf : ∀ u, f u = if u ≤ 0 then c₀ else if 1 ≤ u then c₁ else p u)
    (hf' : ∀ u, f' u = if u ≤ 0 then 0 else if 1 ≤ u then 0 else p' u)
    (hp : ∀ u, HasDerivAt p (p' u) u)
    (hp0 : p 0 = c₀) (hp1 : p 1 = c₁) (hp'0 : p' 0 = 0) (hp'1 : p' 1 = 0) (u : ℝ) :
    HasDerivAt f (f' u) u := by
  have hnhds_ne : ∀ a : ℝ, (𝓝[≠] a) = 𝓝[<] a ⊔ 𝓝[>] a := fun a => by
    rw [← nhdsWithin_union]
    congr 1; ext x; exact ne_iff_lt_or_gt
  by_cases hu0 : u < 0
  · have hev : f =ᶠ[𝓝 u] fun _ => c₀ := by
      filter_upwards [Iio_mem_nhds hu0] with x hx
      rw [hf x, if_pos (mem_Iio.mp hx).le]
    have hval : f' u = 0 := by rw [hf' u, if_pos hu0.le]
    rw [hval]
    exact (hasDerivAt_const u c₀).congr_of_eventuallyEq hev
  · push Not at hu0
    by_cases hu1 : 1 < u
    · have hev : f =ᶠ[𝓝 u] fun _ => c₁ := by
        filter_upwards [Ioi_mem_nhds hu1] with x hx
        have hx1 : 1 < x := mem_Ioi.mp hx
        rw [hf x, if_neg (by linarith), if_pos hx1.le]
      have hval : f' u = 0 := by rw [hf' u, if_neg (by linarith), if_pos hu1.le]
      rw [hval]
      exact (hasDerivAt_const u c₁).congr_of_eventuallyEq hev
    · push Not at hu1
      by_cases h0 : u = 0
      · subst h0
        have hval : f' 0 = 0 := by rw [hf' 0, if_pos le_rfl]
        rw [hval]
        have hL : HasDerivWithinAt f 0 (Iic 0) 0 := by
          refine (hasDerivAt_const (0 : ℝ) c₀).hasDerivWithinAt.congr ?_ (by rw [hf 0, if_pos le_rfl])
          intro x hx; rw [hf x, if_pos (mem_Iic.mp hx)]
        have hR : HasDerivWithinAt f 0 (Ici 0) 0 := by
          have hp0' : HasDerivWithinAt p 0 (Ici 0) 0 := by
            have := (hp 0).hasDerivWithinAt (s := Ici 0)
            rwa [hp'0] at this
          refine hp0'.congr_of_eventuallyEq ?_ (by rw [hf 0, if_pos le_rfl, hp0])
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
            self_mem_nhdsWithin] with x hx1 hx0
          have hx0' : 0 ≤ x := mem_Ici.mp hx0
          have hx1' : x < 1 := mem_Iio.mp hx1
          by_cases hx0eq : x = 0
          · subst hx0eq; rw [hf 0, if_pos le_rfl, hp0]
          · rw [hf x, if_neg (not_le_of_gt (lt_of_le_of_ne hx0' (Ne.symm hx0eq))),
              if_neg (not_le_of_gt hx1')]
        rw [hasDerivAt_iff_tendsto_slope, hnhds_ne 0, tendsto_sup]
        exact ⟨(hasDerivWithinAt_iff_tendsto_slope.mp hL).mono_left
            (nhdsWithin_mono 0 fun x hx => ⟨le_of_lt (mem_Iio.mp hx), ne_of_lt (mem_Iio.mp hx)⟩),
          (hasDerivWithinAt_iff_tendsto_slope.mp hR).mono_left
            (nhdsWithin_mono 0 fun x hx => ⟨le_of_lt (mem_Ioi.mp hx), ne_of_gt (mem_Ioi.mp hx)⟩)⟩
      · by_cases h1 : u = 1
        · subst h1
          have hval : f' 1 = 0 := by rw [hf' 1, if_neg (by norm_num), if_pos le_rfl]
          rw [hval]
          have hR : HasDerivWithinAt f 0 (Ici 1) 1 := by
            refine (hasDerivAt_const (1 : ℝ) c₁).hasDerivWithinAt.congr ?_
              (by rw [hf 1, if_neg (by norm_num), if_pos le_rfl])
            intro x hx; rw [hf x, if_neg (by linarith [mem_Ici.mp hx]), if_pos (mem_Ici.mp hx)]
          have hL : HasDerivWithinAt f 0 (Iic 1) 1 := by
            have hp1' : HasDerivWithinAt p 0 (Iic 1) 1 := by
              have := (hp 1).hasDerivWithinAt (s := Iic 1)
              rwa [hp'1] at this
            refine hp1'.congr_of_eventuallyEq ?_
              (by rw [hf 1, if_neg (by norm_num), if_pos le_rfl, hp1])
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one),
              self_mem_nhdsWithin] with x hx0 hx1
            have hx0' : 0 < x := mem_Ioi.mp hx0
            have hx1' : x ≤ 1 := mem_Iic.mp hx1
            by_cases hx1eq : x = 1
            · subst hx1eq; rw [hf 1, if_neg (by norm_num), if_pos le_rfl, hp1]
            · rw [hf x, if_neg (not_le_of_gt hx0'),
                if_neg (not_le_of_gt (lt_of_le_of_ne hx1' hx1eq))]
          rw [hasDerivAt_iff_tendsto_slope, hnhds_ne 1, tendsto_sup]
          exact ⟨(hasDerivWithinAt_iff_tendsto_slope.mp hL).mono_left
              (nhdsWithin_mono 1 fun x hx => ⟨le_of_lt (mem_Iio.mp hx), ne_of_lt (mem_Iio.mp hx)⟩),
            (hasDerivWithinAt_iff_tendsto_slope.mp hR).mono_left
              (nhdsWithin_mono 1 fun x hx => ⟨le_of_lt (mem_Ioi.mp hx), ne_of_gt (mem_Ioi.mp hx)⟩)⟩
        · have hu0' : 0 < u := lt_of_le_of_ne hu0 (Ne.symm h0)
          have hu1' : u < 1 := lt_of_le_of_ne hu1 h1
          have hev : f =ᶠ[𝓝 u] p := by
            filter_upwards [Ioo_mem_nhds hu0' hu1'] with x hx
            rw [hf x, if_neg (not_le_of_gt hx.1), if_neg (not_le_of_gt hx.2)]
          have hval : f' u = p' u := by
            rw [hf' u, if_neg (not_le_of_gt hu0'), if_neg (not_le_of_gt hu1')]
          rw [hval]
          exact (hp u).congr_of_eventuallyEq hev

private lemma hasDerivAt_bump (u : ℝ) : HasDerivAt bump (bump1 u) u := by
  refine hasDerivAt_of_piecewise_poly bump bump1
    (fun x => 1 - 35 * x ^ 4 + 84 * x ^ 5 - 70 * x ^ 6 + 20 * x ^ 7)
    (fun x => -140 * x ^ 3 + 420 * x ^ 4 - 420 * x ^ 5 + 140 * x ^ 6) 1 0
    (fun _ => rfl) (fun _ => rfl) (fun x => ?_) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) u
  have h := (((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 4 x).const_mul 35)).add
    ((hasDerivAt_pow 5 x).const_mul 84)).sub ((hasDerivAt_pow 6 x).const_mul 70)).add
    ((hasDerivAt_pow 7 x).const_mul 20))
  exact hasDerivAt_eq h (by norm_num; ring)

private lemma hasDerivAt_bump1 (u : ℝ) : HasDerivAt bump1 (bump2 u) u := by
  refine hasDerivAt_of_piecewise_poly bump1 bump2
    (fun x => -140 * x ^ 3 + 420 * x ^ 4 - 420 * x ^ 5 + 140 * x ^ 6)
    (fun x => -420 * x ^ 2 + 1680 * x ^ 3 - 2100 * x ^ 4 + 840 * x ^ 5) 0 0
    (fun _ => rfl) (fun _ => rfl) (fun x => ?_) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) u
  have h := ((((hasDerivAt_pow 3 x).const_mul (-140 : ℝ)).add
    ((hasDerivAt_pow 4 x).const_mul 420)).sub ((hasDerivAt_pow 5 x).const_mul 420)).add
    ((hasDerivAt_pow 6 x).const_mul 140)
  exact hasDerivAt_eq h (by norm_num; ring)

private lemma hasDerivAt_bump2 (u : ℝ) : HasDerivAt bump2 (bump3 u) u := by
  refine hasDerivAt_of_piecewise_poly bump2 bump3
    (fun x => -420 * x ^ 2 + 1680 * x ^ 3 - 2100 * x ^ 4 + 840 * x ^ 5)
    (fun x => -840 * x + 5040 * x ^ 2 - 8400 * x ^ 3 + 4200 * x ^ 4) 0 0
    (fun _ => rfl) (fun _ => rfl) (fun x => ?_) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) u
  have h := ((((hasDerivAt_pow 2 x).const_mul (-420 : ℝ)).add
    ((hasDerivAt_pow 3 x).const_mul 1680)).sub ((hasDerivAt_pow 4 x).const_mul 2100)).add
    ((hasDerivAt_pow 5 x).const_mul 840)
  exact hasDerivAt_eq h (by norm_num; ring)

private lemma continuous_bump3 : Continuous bump3 := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  let p : ℝ → ℝ := fun x => -840 * x + 5040 * x ^ 2 - 8400 * x ^ 3 + 4200 * x ^ 4
  have hp_cont : Continuous p := by fun_prop
  by_cases hu0 : u < 0
  · exact continuousAt_const.congr (Filter.EventuallyEq.symm (by
      filter_upwards [Iio_mem_nhds hu0] with x hx; unfold bump3; rw [if_pos (mem_Iio.mp hx).le]))
  · push Not at hu0
    by_cases hu1 : 1 < u
    · exact continuousAt_const.congr (Filter.EventuallyEq.symm (by
        filter_upwards [Ioi_mem_nhds hu1] with x hx
        have hx1 : 1 < x := mem_Ioi.mp hx
        unfold bump3; rw [if_neg (by linarith), if_pos hx1.le]))
    · push Not at hu1
      by_cases h0 : u = 0
      · subst h0
        have hL : ContinuousWithinAt bump3 (Iic 0) 0 :=
          (continuousWithinAt_const (b := (0 : ℝ))).congr
            (fun x hx => by unfold bump3; rw [if_pos (mem_Iic.mp hx)])
            (by unfold bump3; rw [if_pos le_rfl])
        have hR : ContinuousWithinAt bump3 (Ici 0) 0 := by
          have hp0 : p 0 = 0 := by dsimp [p]; norm_num
          refine (hp_cont.continuousWithinAt).congr_of_eventuallyEq ?_ (by unfold bump3; rw [if_pos le_rfl, hp0])
          filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one), self_mem_nhdsWithin] with x hx1 hx0
          have hx0' : 0 ≤ x := mem_Ici.mp hx0
          have hx1' : x < 1 := mem_Iio.mp hx1
          by_cases hx0eq : x = 0
          · subst hx0eq; unfold bump3; rw [if_pos le_rfl, hp0]
          · unfold bump3; rw [if_neg (not_le_of_gt (lt_of_le_of_ne hx0' (Ne.symm hx0eq))),
              if_neg (not_le_of_gt hx1')]
        exact continuousAt_iff_continuous_left_right.mpr ⟨hL, hR⟩
      · by_cases h1 : u = 1
        · subst h1
          have hR : ContinuousWithinAt bump3 (Ici 1) 1 :=
            (continuousWithinAt_const (b := (0 : ℝ))).congr
              (fun x hx => by unfold bump3; rw [if_neg (by linarith [mem_Ici.mp hx]), if_pos (mem_Ici.mp hx)])
              (by unfold bump3; rw [if_neg (by norm_num), if_pos le_rfl])
          have hL : ContinuousWithinAt bump3 (Iic 1) 1 := by
            have hp1 : p 1 = 0 := by dsimp [p]; norm_num
            refine (hp_cont.continuousWithinAt).congr_of_eventuallyEq ?_
              (by unfold bump3; rw [if_neg (by norm_num), if_pos le_rfl, hp1])
            filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds zero_lt_one), self_mem_nhdsWithin] with x hx0 hx1
            have hx0' : 0 < x := mem_Ioi.mp hx0
            have hx1' : x ≤ 1 := mem_Iic.mp hx1
            by_cases hx1eq : x = 1
            · subst hx1eq; unfold bump3; rw [if_neg (by norm_num), if_pos le_rfl, hp1]
            · unfold bump3; rw [if_neg (not_le_of_gt hx0'), if_neg (not_le_of_gt (lt_of_le_of_ne hx1' hx1eq))]
          exact continuousAt_iff_continuous_left_right.mpr ⟨hL, hR⟩
        · exact (hp_cont.continuousAt).congr (Filter.EventuallyEq.symm (by
            filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne hu0 (Ne.symm h0))
              (lt_of_le_of_ne hu1 h1)] with x hx
            unfold bump3; rw [if_neg (not_le_of_gt hx.1), if_neg (not_le_of_gt hx.2)]))

private lemma bump_bounds (u : ℝ) :
    0 ≤ bump u ∧ bump u ≤ 1 ∧ |bump1 u| ≤ 1200 ∧ |bump2 u| ≤ 6000 ∧ |bump3 u| ≤ 20000 := by
  unfold bump bump1 bump2 bump3
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · push Not at h0 h1
    have h0' : 0 ≤ u := h0.le
    have h1' : u ≤ 1 := h1.le
    have hu2 : u ^ 2 ≤ 1 := by nlinarith
    have hu3 : u ^ 3 ≤ 1 := by nlinarith
    have hu4 : u ^ 4 ≤ 1 := by nlinarith
    have hu5 : u ^ 5 ≤ 1 := by nlinarith
    have hu6 : u ^ 6 ≤ 1 := by nlinarith
    have hu7 : u ^ 7 ≤ 1 := by nlinarith
    have hb_ge : 0 ≤ 1 - 35 * u ^ 4 + 84 * u ^ 5 - 70 * u ^ 6 + 20 * u ^ 7 := by
      have hfac : 1 - 35 * u ^ 4 + 84 * u ^ 5 - 70 * u ^ 6 + 20 * u ^ 7 =
          (1 - u) ^ 4 * (1 + 4 * u + 10 * u ^ 2 + 20 * u ^ 3) := by ring
      rw [hfac]; positivity
    have hb_le : 1 - 35 * u ^ 4 + 84 * u ^ 5 - 70 * u ^ 6 + 20 * u ^ 7 ≤ 1 := by
      have hfac : 1 - (1 - 35 * u ^ 4 + 84 * u ^ 5 - 70 * u ^ 6 + 20 * u ^ 7) =
          u ^ 4 * (35 - 84 * u + 70 * u ^ 2 - 20 * u ^ 3) := by ring
      have hpos : 0 ≤ 35 - 84 * u + 70 * u ^ 2 - 20 * u ^ 3 := by
        have : 35 - 84 * u + 70 * u ^ 2 - 20 * u ^ 3 =
            20 * (1 - u) ^ 3 + 10 * (1 - u) ^ 2 + 4 * (1 - u) + 1 := by ring
        rw [this]; positivity
      nlinarith [mul_nonneg (pow_nonneg h0' 4) hpos]
    refine ⟨hb_ge, hb_le, ?_, ?_, ?_⟩
    · rw [abs_le]; constructor <;> nlinarith
    · rw [abs_le]; constructor <;> nlinarith
    · rw [abs_le]; constructor <;> nlinarith

private lemma taylor_order_three {g g1 g2 g3 : ℝ → ℝ}
    (hg1 : ∀ t, HasDerivAt g (g1 t) t)
    (hg2 : ∀ t, HasDerivAt g1 (g2 t) t)
    (hg3 : ∀ t, HasDerivAt g2 (g3 t) t)
    (hc3 : Continuous g3) {M : ℝ} (hM : ∀ t ∈ Icc (0 : ℝ) 1, |g3 t| ≤ M) :
    |g 1 - (g 0 + g1 0 + g2 0 / 2)| ≤ M / 6 := by
  have hc2 : Continuous g2 := continuous_iff_continuousAt.mpr fun t => (hg3 t).continuousAt
  have hc1' : Continuous g1 := continuous_iff_continuousAt.mpr fun t => (hg2 t).continuousAt
  have h1sub : ∀ t : ℝ, HasDerivAt (fun x : ℝ => 1 - x) (-1) t := fun t =>
    hasDerivAt_eq ((hasDerivAt_id' t).const_sub (1 : ℝ)) (by ring)
  have hi_g1 : IntervalIntegrable g1 volume 0 1 := hc1'.intervalIntegrable 0 1
  have hi_1g2 : IntervalIntegrable (fun t : ℝ => (1 - t) * g2 t) volume 0 1 :=
    (show Continuous (fun t : ℝ => (1 - t) * g2 t) from
      (continuous_const.sub continuous_id).mul hc2).intervalIntegrable 0 1
  have hi_2g3 : IntervalIntegrable (fun t : ℝ => (1 - t) ^ 2 / 2 * g3 t) volume 0 1 :=
    (show Continuous (fun t : ℝ => (1 - t) ^ 2 / 2 * g3 t) from
      (((continuous_const.sub continuous_id).pow 2).div_const 2).mul hc3).intervalIntegrable 0 1
  have hstep1 : g 1 - g 0 = ∫ t in (0 : ℝ)..1, g1 t :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hg1 t) hi_g1).symm
  have hstep2 : (∫ t in (0 : ℝ)..1, g1 t) - g1 0 = ∫ t in (0 : ℝ)..1, (1 - t) * g2 t := by
    let F : ℝ → ℝ := fun t => -(1 - t) * g1 t
    have hF : ∀ t, HasDerivAt F (g1 t - (1 - t) * g2 t) t := fun t => by
      have h1 : HasDerivAt (fun x : ℝ => -(1 - x)) 1 t :=
        hasDerivAt_eq (h1sub t).neg (by ring)
      exact hasDerivAt_eq (h1.mul (hg2 t)) (by ring)
    have hint : ∫ t in (0 : ℝ)..1, (g1 t - (1 - t) * g2 t) = F 1 - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) (hi_g1.sub hi_1g2)
    rw [intervalIntegral.integral_sub hi_g1 hi_1g2] at hint
    dsimp [F] at hint
    linarith
  have hstep3 : (∫ t in (0 : ℝ)..1, (1 - t) * g2 t) - g2 0 / 2 =
      ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 / 2 * g3 t := by
    let F : ℝ → ℝ := fun t => -(1 - t) ^ 2 / 2 * g2 t
    have hF : ∀ t, HasDerivAt F ((1 - t) * g2 t - (1 - t) ^ 2 / 2 * g3 t) t := fun t => by
      have h1 : HasDerivAt (fun x : ℝ => -(1 - x) ^ 2 / 2) (1 - t) t :=
        hasDerivAt_eq (((h1sub t).pow 2).neg.div_const 2) (by simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one]; ring)
      exact hasDerivAt_eq (h1.mul (hg3 t)) (by ring)
    have hint : ∫ t in (0 : ℝ)..1, ((1 - t) * g2 t - (1 - t) ^ 2 / 2 * g3 t) = F 1 - F 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) (hi_1g2.sub hi_2g3)
    rw [intervalIntegral.integral_sub hi_1g2 hi_2g3] at hint
    dsimp [F] at hint
    linarith
  have hident : g 1 - (g 0 + g1 0 + g2 0 / 2) = ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 / 2 * g3 t := by
    linarith
  rw [hident]
  have hi_2M : IntervalIntegrable (fun t : ℝ => (1 - t) ^ 2 / 2 * M) volume 0 1 :=
    (show Continuous (fun t : ℝ => (1 - t) ^ 2 / 2 * M) from
      (((continuous_const.sub continuous_id).pow 2).div_const 2).mul continuous_const).intervalIntegrable 0 1
  have hbound : |∫ t in (0 : ℝ)..1, (1 - t) ^ 2 / 2 * g3 t| ≤
      ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 / 2 * M := by
    calc |∫ t in (0 : ℝ)..1, (1 - t) ^ 2 / 2 * g3 t|
        ≤ ∫ t in (0 : ℝ)..1, |(1 - t) ^ 2 / 2 * g3 t| :=
          intervalIntegral.abs_integral_le_integral_abs zero_le_one
      _ ≤ ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 / 2 * M := by
          refine intervalIntegral.integral_mono_on zero_le_one hi_2g3.abs hi_2M fun t ht => ?_
          rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (1 - t) ^ 2 / 2)]
          exact mul_le_mul_of_nonneg_left (hM t ht) (by positivity)
  have heval : ∫ t in (0 : ℝ)..1, (1 - t) ^ 2 / 2 * M = M / 6 := by
    let F : ℝ → ℝ := fun t => -(1 - t) ^ 3 / 6 * M
    have hF : ∀ t, HasDerivAt F ((1 - t) ^ 2 / 2 * M) t := fun t =>
      hasDerivAt_eq ((((h1sub t).pow 3).neg.div_const 6).mul_const M) (by simp only [Nat.cast_ofNat, Nat.reduceSub]; ring)
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t) hi_2M
    dsimp [F] at this; linarith
  linarith

-- Smooth disk indicator h_{s, η}(x, y) = bump((x^2 + y^2 - s) / η)
private noncomputable def smoothDisk (s η : ℝ) (z : ℝ × ℝ) : ℝ :=
  bump ((z.1 ^ 2 + z.2 ^ 2 - s) / η)

private lemma smoothDisk_taylor (s η : ℝ) (hs : 0 ≤ s) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (a u : ℝ × ℝ) :
    let q0 := (a.1 ^ 2 + a.2 ^ 2 - s) / η
    let L := bump1 q0 * (2 / η) * (a.1 * u.1 + a.2 * u.2)
    let Q := (bump2 q0 * (4 / η ^ 2) * (a.1 * u.1 + a.2 * u.2) ^ 2 +
      bump1 q0 * (2 / η) * (u.1 ^ 2 + u.2 ^ 2)) / 2
    |smoothDisk s η (a.1 + u.1, a.2 + u.2) - (smoothDisk s η a + L + Q)| ≤
      120000 * (1 + s) ^ (3 / 2 : ℝ) / η ^ 3 * (|u.1| ^ 3 + |u.2| ^ 3) := by
  let q : ℝ → ℝ := fun t => ((a.1 + t * u.1) ^ 2 + (a.2 + t * u.2) ^ 2 - s) / η
  let q1 : ℝ → ℝ := fun t => 2 * ((a.1 + t * u.1) * u.1 + (a.2 + t * u.2) * u.2) / η
  let q2 : ℝ := 2 * (u.1 ^ 2 + u.2 ^ 2) / η
  let g : ℝ → ℝ := fun t => bump (q t)
  let g1 : ℝ → ℝ := fun t => bump1 (q t) * q1 t
  let g2 : ℝ → ℝ := fun t => bump2 (q t) * (q1 t) ^ 2 + bump1 (q t) * q2
  let g3 : ℝ → ℝ := fun t => bump3 (q t) * (q1 t) ^ 3 + 3 * bump2 (q t) * q1 t * q2
  have ha1 : ∀ t, HasDerivAt (fun x : ℝ => a.1 + x * u.1) u.1 t := fun t =>
    hasDerivAt_eq (((hasDerivAt_id' t).mul_const u.1).const_add a.1) (by ring)
  have ha2 : ∀ t, HasDerivAt (fun x : ℝ => a.2 + x * u.2) u.2 t := fun t =>
    hasDerivAt_eq (((hasDerivAt_id' t).mul_const u.2).const_add a.2) (by ring)
  have hq1 : ∀ t, HasDerivAt q (q1 t) t := fun t =>
    hasDerivAt_eq (((((ha1 t).pow 2).add ((ha2 t).pow 2)).sub_const s).div_const η)
      (by dsimp [q1]; norm_num; ring)
  have hq2 : ∀ t, HasDerivAt q1 q2 t := fun t =>
    hasDerivAt_eq ((((((ha1 t).mul_const u.1).add ((ha2 t).mul_const u.2)).const_mul 2)).div_const η)
      (by dsimp [q2]; ring)
  have hg1 : ∀ t, HasDerivAt g (g1 t) t := fun t => (hasDerivAt_bump (q t)).comp t (hq1 t)
  have hg2 : ∀ t, HasDerivAt g1 (g2 t) t := fun t =>
    hasDerivAt_eq (((hasDerivAt_bump1 (q t)).comp t (hq1 t)).mul (hq2 t))
      (by dsimp [g2]; ring)
  have hg3 : ∀ t, HasDerivAt g2 (g3 t) t := fun t => by
    have hA := ((hasDerivAt_bump2 (q t)).comp t (hq1 t)).mul ((hq2 t).pow 2)
    have hB := ((hasDerivAt_bump1 (q t)).comp t (hq1 t)).mul_const q2
    exact hasDerivAt_eq (hA.add hB) (by dsimp [g3]; norm_num; ring)
  have hc_q : Continuous q := by fun_prop
  have hc_q1 : Continuous q1 := by fun_prop
  have hc2 : Continuous bump2 := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_bump2 x).continuousAt
  have hc3 : Continuous g3 :=
    ((continuous_bump3.comp hc_q).mul (hc_q1.pow 3)).add
      (((hc2.comp hc_q).const_mul 3).mul hc_q1 |>.mul continuous_const)
  have hM : ∀ t ∈ Icc (0 : ℝ) 1,
      |g3 t| ≤ 720000 * (1 + s) ^ (3 / 2 : ℝ) / η ^ 3 * (|u.1| ^ 3 + |u.2| ^ 3) := by
    intro t _
    by_cases hqt : q t ≤ 0 ∨ 1 ≤ q t
    · have hb20 : bump2 (q t) = 0 := by
        unfold bump2
        rcases hqt with h | h
        · rw [if_pos h]
        · split_ifs <;> rfl
      have hb30 : bump3 (q t) = 0 := by
        unfold bump3
        rcases hqt with h | h
        · rw [if_pos h]
        · split_ifs <;> rfl
      have hg30 : g3 t = 0 := by dsimp [g3]; rw [hb20, hb30]; ring
      rw [hg30, abs_zero]
      positivity
    · push Not at hqt
      have hrad : (a.1 + t * u.1) ^ 2 + (a.2 + t * u.2) ^ 2 ≤ 1 + s := by
        have hlt : (a.1 + t * u.1) ^ 2 + (a.2 + t * u.2) ^ 2 - s < η :=
          (div_lt_one hη0).mp hqt.2
        linarith
      let rU := Real.sqrt (u.1 ^ 2 + u.2 ^ 2)
      have hrU_sq : rU ^ 2 = u.1 ^ 2 + u.2 ^ 2 := Real.sq_sqrt (by positivity)
      have hcs : |(a.1 + t * u.1) * u.1 + (a.2 + t * u.2) * u.2| ≤
          Real.sqrt (1 + s) * rU := by
        have hsq : ((a.1 + t * u.1) * u.1 + (a.2 + t * u.2) * u.2) ^ 2 ≤
            (1 + s) * rU ^ 2 := by
          rw [hrU_sq]
          nlinarith [sq_nonneg ((a.1 + t * u.1) * u.2 - (a.2 + t * u.2) * u.1),
            sq_nonneg u.1, sq_nonneg u.2]
        have hsq2 : ((a.1 + t * u.1) * u.1 + (a.2 + t * u.2) * u.2) ^ 2 ≤
            (Real.sqrt (1 + s) * rU) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]; exact hsq
        exact abs_le_of_sq_le_sq hsq2 (by positivity)
      have hq1_le : |q1 t| ≤ 2 * Real.sqrt (1 + s) * rU / η := by
        dsimp [q1]
        rw [abs_div, abs_of_pos hη0, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact div_le_div_of_nonneg_right (by linarith) hη0.le
      have hq2_le : |q2| = 2 * rU ^ 2 / η := by
        dsimp [q2]; rw [hrU_sq, abs_of_nonneg (by positivity)]
      have hb := bump_bounds (q t)
      have hs1 : (1 : ℝ) ≤ 1 + s := by linarith
      have hsqrt_ge : 1 ≤ Real.sqrt (1 + s) :=
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + s) := Real.sqrt_le_sqrt hs1
      have hsqrt_pow3 : (Real.sqrt (1 + s)) ^ 3 = (1 + s) ^ (3 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
        norm_num
      have hrU_cube : rU ^ 3 ≤ 3 * (|u.1| ^ 3 + |u.2| ^ 3) := by
        let M0 := max |u.1| |u.2|
        have hM0_nn : 0 ≤ M0 := le_trans (abs_nonneg _) (le_max_left _ _)
        have hsq_le : rU ^ 2 ≤ 2 * M0 ^ 2 := by
          rw [hrU_sq]
          have h1 : u.1 ^ 2 ≤ M0 ^ 2 := by
            rw [← sq_abs u.1]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_left _ _) 2
          have h2 : u.2 ^ 2 ≤ M0 ^ 2 := by
            rw [← sq_abs u.2]; exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) 2
          linarith
        have hrU_le : rU ≤ Real.sqrt 2 * M0 := by
          have hsq2 : rU ^ 2 ≤ (Real.sqrt 2 * M0) ^ 2 :=
            calc rU ^ 2 ≤ 2 * M0 ^ 2 := hsq_le
              _ = (Real.sqrt 2 * M0) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
          exact le_of_sq_le_sq hsq2 (by positivity)
        have hM3 : M0 ^ 3 ≤ |u.1| ^ 3 + |u.2| ^ 3 := by
          dsimp only [M0]
          rcases le_total |u.1| |u.2| with h | h
          · rw [max_eq_right h]; linarith [pow_nonneg (abs_nonneg u.1) 3]
          · rw [max_eq_left h]; linarith [pow_nonneg (abs_nonneg u.2) 3]
        have hs2 : (Real.sqrt 2) ^ 3 ≤ 3 := by
          have h1 : (Real.sqrt 2) ^ 3 = 2 * Real.sqrt 2 := by
            rw [pow_succ, Real.sq_sqrt (by norm_num)]
          rw [h1]
          have h2 : Real.sqrt 2 ≤ 3 / 2 := by
            rw [Real.sqrt_le_iff]; norm_num
          linarith
        calc rU ^ 3 ≤ (Real.sqrt 2 * M0) ^ 3 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hrU_le 3
          _ = (Real.sqrt 2) ^ 3 * M0 ^ 3 := mul_pow _ _ _
          _ ≤ 3 * M0 ^ 3 := mul_le_mul_of_nonneg_right hs2 (pow_nonneg hM0_nn 3)
          _ ≤ 3 * (|u.1| ^ 3 + |u.2| ^ 3) := by linarith
      have hterm1 : |bump3 (q t) * (q1 t) ^ 3| ≤
          160000 * (1 + s) ^ (3 / 2 : ℝ) / η ^ 3 * rU ^ 3 := by
        rw [abs_mul, abs_pow]
        have hq1_3 : |q1 t| ^ 3 ≤ (2 * Real.sqrt (1 + s) * rU / η) ^ 3 :=
          pow_le_pow_left₀ (abs_nonneg _) hq1_le 3
        calc |bump3 (q t)| * |q1 t| ^ 3
            ≤ 20000 * (2 * Real.sqrt (1 + s) * rU / η) ^ 3 :=
              mul_le_mul hb.2.2.2.2 hq1_3 (by positivity) (by norm_num)
          _ = 160000 * (Real.sqrt (1 + s)) ^ 3 / η ^ 3 * rU ^ 3 := by ring
          _ = 160000 * (1 + s) ^ (3 / 2 : ℝ) / η ^ 3 * rU ^ 3 := by rw [hsqrt_pow3]
      have hterm2 : |3 * bump2 (q t) * q1 t * q2| ≤
          72000 * (1 + s) ^ (3 / 2 : ℝ) / η ^ 3 * rU ^ 3 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), hq2_le]
        have h1 : 3 * |bump2 (q t)| * |q1 t| * (2 * rU ^ 2 / η) ≤
            3 * 6000 * (2 * Real.sqrt (1 + s) * rU / η) * (2 * rU ^ 2 / η) := by
          gcongr
          exact hb.2.2.2.1
        have h2 : 3 * 6000 * (2 * Real.sqrt (1 + s) * rU / η) * (2 * rU ^ 2 / η) =
            72000 * Real.sqrt (1 + s) / η ^ 2 * rU ^ 3 := by ring
        have h3 : Real.sqrt (1 + s) ≤ (1 + s) ^ (3 / 2 : ℝ) := by
          rw [← hsqrt_pow3]
          calc Real.sqrt (1 + s) = Real.sqrt (1 + s) * 1 ^ 2 := by ring
            _ ≤ Real.sqrt (1 + s) * (Real.sqrt (1 + s)) ^ 2 := by
                gcongr
            _ = (Real.sqrt (1 + s)) ^ 3 := by ring
        have h4 : (1 : ℝ) / η ^ 2 ≤ 1 / η ^ 3 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [sq_nonneg η]
        calc _ ≤ 72000 * Real.sqrt (1 + s) / η ^ 2 * rU ^ 3 := by linarith
          _ = 72000 * Real.sqrt (1 + s) * (1 / η ^ 2) * rU ^ 3 := by ring
          _ ≤ 72000 * (1 + s) ^ (3 / 2 : ℝ) * (1 / η ^ 3) * rU ^ 3 := by
              have hnn : 0 ≤ (1 + s) ^ (3 / 2 : ℝ) := Real.rpow_nonneg (by linarith) _
              have hnn2 : 0 ≤ 1 / η ^ 2 := by positivity
              have hnn3 : 0 ≤ rU ^ 3 := by positivity
              have hm1 := mul_le_mul_of_nonneg_left h3 (by norm_num : (0 : ℝ) ≤ 72000)
              have hm2 := mul_le_mul hm1 h4 hnn2 (by positivity)
              exact mul_le_mul_of_nonneg_right hm2 hnn3
          _ = 72000 * (1 + s) ^ (3 / 2 : ℝ) / η ^ 3 * rU ^ 3 := by ring
      have hsum_coef : 160000 * (1 + s) ^ (3 / 2 : ℝ) / η ^ 3 * rU ^ 3 +
          72000 * (1 + s) ^ (3 / 2 : ℝ) / η ^ 3 * rU ^ 3 =
          232000 * (1 + s) ^ (3 / 2 : ℝ) / η ^ 3 * rU ^ 3 := by ring
      calc |g3 t| ≤ |bump3 (q t) * (q1 t) ^ 3| + |3 * bump2 (q t) * q1 t * q2| := abs_add_le _ _
        _ ≤ 232000 * (1 + s) ^ (3 / 2 : ℝ) / η ^ 3 * rU ^ 3 := by linarith
        _ ≤ 232000 * (1 + s) ^ (3 / 2 : ℝ) / η ^ 3 * (3 * (|u.1| ^ 3 + |u.2| ^ 3)) := by
            gcongr
        _ = 696000 * ((1 + s) ^ (3 / 2 : ℝ) / η ^ 3 * (|u.1| ^ 3 + |u.2| ^ 3)) := by ring
        _ ≤ 720000 * ((1 + s) ^ (3 / 2 : ℝ) / η ^ 3 * (|u.1| ^ 3 + |u.2| ^ 3)) := by
            have : 0 ≤ (1 + s) ^ (3 / 2 : ℝ) / η ^ 3 * (|u.1| ^ 3 + |u.2| ^ 3) := by positivity
            linarith
        _ = 720000 * (1 + s) ^ (3 / 2 : ℝ) / η ^ 3 * (|u.1| ^ 3 + |u.2| ^ 3) := by ring
  have htay := taylor_order_three hg1 hg2 hg3 hc3 hM
  have heq1 : g 1 = smoothDisk s η (a.1 + u.1, a.2 + u.2) := by
    simp [g, q, smoothDisk]
  have heq0 : g 0 = smoothDisk s η a := by
    simp [g, q, smoothDisk]
  have heq_g1 : g1 0 = bump1 ((a.1 ^ 2 + a.2 ^ 2 - s) / η) * (2 / η) * (a.1 * u.1 + a.2 * u.2) := by
    simp only [g1, q, q1, zero_mul, add_zero]; ring
  have heq_g2 : g2 0 / 2 = (bump2 ((a.1 ^ 2 + a.2 ^ 2 - s) / η) * (4 / η ^ 2) *
      (a.1 * u.1 + a.2 * u.2) ^ 2 +
      bump1 ((a.1 ^ 2 + a.2 ^ 2 - s) / η) * (2 / η) * (u.1 ^ 2 + u.2 ^ 2)) / 2 := by
    simp only [g2, q, q1, q2, zero_mul, add_zero]; ring
  rw [heq1, heq0, heq_g1, heq_g2] at htay
  calc _ ≤ 720000 * (1 + s) ^ (3 / 2 : ℝ) / η ^ 3 * (|u.1| ^ 3 + |u.2| ^ 3) / 6 := htay
    _ = 120000 * (1 + s) ^ (3 / 2 : ℝ) / η ^ 3 * (|u.1| ^ 3 + |u.2| ^ 3) := by ring

-- Sub-Gaussian MGF bound: (e^x + e^{-x})/2 ≤ e^{x^2}
private lemma cosh_le_exp_sq (x : ℝ) : (Real.exp x + Real.exp (-x)) / 2 ≤ Real.exp (x ^ 2) := by
  suffices h : ∀ y : ℝ, 0 ≤ y → (Real.exp y + Real.exp (-y)) / 2 ≤ Real.exp (y ^ 2) by
    rcases le_total 0 x with hx | hx
    · exact h x hx
    · have := h (-x) (neg_nonneg.mpr hx)
      simpa [add_comm, neg_sq] using this
  intro y hy
  by_cases hy1 : 1 ≤ y
  · have h1 : y ≤ y ^ 2 := by nlinarith
    have h2 : -y ≤ y := by linarith
    have he1 : Real.exp y ≤ Real.exp (y ^ 2) := Real.exp_le_exp.mpr h1
    have he2 : Real.exp (-y) ≤ Real.exp y := Real.exp_le_exp.mpr h2
    linarith
  · push Not at hy1
    have h1 : (Real.exp y + Real.exp (-y)) / 2 ≤ 1 + y ^ 2 := by
      let f : ℝ → ℝ := fun t => 1 + t ^ 2 - (Real.exp t + Real.exp (-t)) / 2
      let f' : ℝ → ℝ := fun t => 2 * t - (Real.exp t - Real.exp (-t)) / 2
      let f'' : ℝ → ℝ := fun t => 2 - (Real.exp t + Real.exp (-t)) / 2
      have hf1 : ∀ t, HasDerivAt f (f' t) t := fun t => by
        have h := ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_pow 2 t)).sub
          (((Real.hasDerivAt_exp t).add ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))).div_const 2)
        exact hasDerivAt_eq h (by dsimp [f']; norm_num; ring)
      have hf2 : ∀ t, HasDerivAt f' (f'' t) t := fun t => by
        have h := ((hasDerivAt_id t).const_mul 2).sub
          (((Real.hasDerivAt_exp t).sub ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))).div_const 2)
        exact hasDerivAt_eq h (by dsimp [f'']; ring)
      have hf''_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f'' t := by
        intro t ht
        dsimp [f'']
        have he1 : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ht.2
        have he2 : Real.exp (-t) ≤ Real.exp 0 := Real.exp_le_exp.mpr (by linarith [ht.1])
        have he1' : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        rw [Real.exp_zero] at he2
        linarith
      have hf'_mono : MonotoneOn f' (Icc 0 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (continuous_iff_continuousAt.mpr fun t => (hf2 t).continuousAt).continuousOn
          (fun t _ => (hf2 t).differentiableAt.differentiableWithinAt)
          (fun t ht => by rw [(hf2 t).deriv]; exact hf''_nn t (interior_subset ht))
      have hf'_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ f' t := fun t ht => by
        have h0 : f' 0 = 0 := by dsimp [f']; simp
        rw [← h0]; exact hf'_mono ⟨le_rfl, zero_le_one⟩ ht ht.1
      have hf_mono : MonotoneOn f (Icc 0 1) :=
        monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
          (continuous_iff_continuousAt.mpr fun t => (hf1 t).continuousAt).continuousOn
          (fun t _ => (hf1 t).differentiableAt.differentiableWithinAt)
          (fun t ht => by rw [(hf1 t).deriv]; exact hf'_nn t (interior_subset ht))
      have h0 : f 0 = 0 := by dsimp [f]; simp
      have hfy : 0 ≤ f y := by rw [← h0]; exact hf_mono ⟨le_rfl, zero_le_one⟩ ⟨hy, hy1.le⟩ hy
      dsimp [f] at hfy; linarith
    exact le_trans h1 (by linarith [Real.add_one_le_exp (y ^ 2)])

private lemma exp_cos_unif2pi_le (a : ℝ) :
    ∫ θ, Real.exp (a * Real.cos θ) ∂unif2pi ≤ Real.exp (a ^ 2) := by
  have hshift : ∫ θ, Real.exp (a * Real.cos θ) ∂unif2pi =
      ∫ θ, Real.exp (-(a * Real.cos θ)) ∂unif2pi := by
    have hmp := measurePreserving_wrap2pi_add Real.pi
    rw [← mp_integral_comp hmp (g := fun θ => Real.exp (a * Real.cos θ)) (by fun_prop)]
    congr 1; ext θ
    rw [cos_wrap2pi, Real.cos_add_pi, mul_neg]
  have hint1 : Integrable (fun θ => Real.exp (a * Real.cos θ)) unif2pi :=
    Integrable.of_bound (by fun_prop) (Real.exp |a|) (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one θ))))
  have hint2 : Integrable (fun θ => Real.exp (-(a * Real.cos θ))) unif2pi :=
    Integrable.of_bound (by fun_prop) (Real.exp |a|) (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (by
        rw [abs_neg, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg a) (Real.abs_cos_le_one θ))))
  have havg : ∫ θ, Real.exp (a * Real.cos θ) ∂unif2pi =
      ∫ θ, (Real.exp (a * Real.cos θ) + Real.exp (-(a * Real.cos θ))) / 2 ∂unif2pi := by
    rw [integral_div, integral_add hint1 hint2, ← hshift]; ring
  rw [havg]
  calc ∫ θ, (Real.exp (a * Real.cos θ) + Real.exp (-(a * Real.cos θ))) / 2 ∂unif2pi
      ≤ ∫ _θ, Real.exp (a ^ 2) ∂unif2pi := by
        refine integral_mono ((hint1.add hint2).div_const 2) (integrable_const _) fun θ => ?_
        calc (Real.exp (a * Real.cos θ) + Real.exp (-(a * Real.cos θ))) / 2
            ≤ Real.exp ((a * Real.cos θ) ^ 2) := cosh_le_exp_sq _
          _ ≤ Real.exp (a ^ 2) := Real.exp_le_exp.mpr (by
              rw [mul_pow]
              exact mul_le_of_le_one_right (sq_nonneg a)
                (by nlinarith [Real.cos_sq_add_sin_sq θ, sq_nonneg (Real.sin θ)]))
    _ = Real.exp (a ^ 2) := by simp

private lemma exp_sin_unif2pi_le (a : ℝ) :
    ∫ θ, Real.exp (a * Real.sin θ) ∂unif2pi ≤ Real.exp (a ^ 2) := by
  have hmp := measurePreserving_wrap2pi_add (Real.pi / 2)
  have heq : ∫ θ, Real.exp (a * Real.sin θ) ∂unif2pi =
      ∫ θ, Real.exp (a * Real.cos θ) ∂unif2pi := by
    rw [← mp_integral_comp hmp (g := fun θ => Real.exp (a * Real.sin θ)) (by fun_prop)]
    congr 1; ext θ
    rw [sin_wrap2pi, Real.sin_add_pi_div_two]
  rw [heq]
  exact exp_cos_unif2pi_le a

-- Gaussian moments for gaussianReal 0 (1/2)
private lemma gaussian_half_moments :
    let ν := gaussianReal 0 (1 / 2 : ℝ≥0)
    Integrable (fun x : ℝ => x) ν ∧
    Integrable (fun x : ℝ => x ^ 2) ν ∧
    Integrable (fun x : ℝ => |x| ^ 3) ν ∧
    (∫ x, x ∂ν = 0) ∧
    (∫ x, x ^ 2 ∂ν = 1 / 2) ∧
    (∫ x, |x| ^ 3 ∂ν ≤ 15) := by
  intro ν
  have hv : (1 / 2 : ℝ≥0) ≠ 0 := by norm_num
  have hint1 : Integrable (fun x : ℝ => x) ν := IsGaussian.integrable_id
  have hint2 : Integrable (fun x : ℝ => x ^ 2) ν := by
    have h := (IsGaussian.memLp_two_id (μ := ν)).integrable_sq
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hint3 : Integrable (fun x : ℝ => |x| ^ 3) ν := by
    have hmem : MemLp (fun x : ℝ => x) 3 ν := IsGaussian.memLp_id ν 3 (by norm_num)
    have := hmem.integrable_norm_rpow (by norm_num) (by norm_num)
    simpa [Real.norm_eq_abs] using this
  have hmean : ∫ x, x ∂ν = 0 := by
    simp [ν, integral_id_gaussianReal]
  have hvar : ∫ x, x ^ 2 ∂ν = 1 / 2 := by
    have h : variance (id : ℝ → ℝ) ν = ((1 / 2 : ℝ≥0) : ℝ) :=
      variance_fun_id_gaussianReal (μ := 0) (v := (1 / 2 : ℝ≥0))
    rw [variance_eq_sub (IsGaussian.memLp_two_id (μ := ν))] at h
    simp only [Pi.pow_apply, id_eq] at h
    rw [hmean] at h
    simpa using h
  have h3 : ∫ x, |x| ^ 3 ∂ν ≤ 15 := by
    rw [show ν = volume.withDensity (gaussianPDF 0 (1 / 2 : ℝ≥0)) from
      gaussianReal_of_var_ne_zero 0 hv]
    rw [integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 (1 / 2))
      (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simp_rw [toReal_gaussianPDF, smul_eq_mul]
    have hpt : ∀ x : ℝ, gaussianPDFReal 0 (1 / 2 : ℝ≥0) x * |x| ^ 3 ≤
        gaussianPDFReal 0 (1 / 2 : ℝ≥0) x + 8 * (Real.pi)⁻¹.sqrt * Real.exp (-(x ^ 2 / 2)) := by
      intro x
      have hpdf_nn : 0 ≤ gaussianPDFReal 0 (1 / 2 : ℝ≥0) x := gaussianPDFReal_nonneg _ _ _
      have hx3 : |x| ^ 3 ≤ 1 + x ^ 4 := by
        have hsq : |x| ^ 4 = x ^ 4 := by
          rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]; ring
        by_cases h1 : |x| ≤ 1
        · have : |x| ^ 3 ≤ 1 := by
            calc |x| ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (abs_nonneg x) h1 3
              _ = 1 := by norm_num
          linarith [pow_nonneg (abs_nonneg x) 4, hsq]
        · push Not at h1
          have : |x| ^ 3 ≤ |x| ^ 4 := by
            calc |x| ^ 3 = |x| ^ 3 * 1 := by ring
              _ ≤ |x| ^ 3 * |x| := mul_le_mul_of_nonneg_left h1.le (by positivity)
              _ = |x| ^ 4 := by ring
          linarith [hsq]
      have hx4 : x ^ 4 * Real.exp (-x ^ 2) ≤ 8 * Real.exp (-(x ^ 2 / 2)) := by
        have hexp : (x ^ 2 / 2) ^ 2 / 2 ≤ Real.exp (x ^ 2 / 2) := by
          have := Real.sum_le_exp_of_nonneg (show 0 ≤ x ^ 2 / 2 by positivity) 3
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
          norm_num at this; nlinarith [sq_nonneg x]
        have hprod : Real.exp (x ^ 2 / 2) * Real.exp (-x ^ 2) = Real.exp (-(x ^ 2 / 2)) := by
          rw [← Real.exp_add]; congr 1; ring
        have hmul := mul_le_mul_of_nonneg_right hexp (Real.exp_pos (-x ^ 2)).le
        rw [hprod] at hmul
        linarith
      have hpdf_eq : gaussianPDFReal 0 (1 / 2 : ℝ≥0) x =
          (Real.pi)⁻¹.sqrt * Real.exp (-x ^ 2) := by
        unfold gaussianPDFReal
        have h1 : (2 : ℝ) * Real.pi * ((1 / 2 : ℝ≥0) : ℝ) = Real.pi := by push_cast; ring
        rw [h1, Real.sqrt_inv]
        congr 2; push_cast; ring
      calc gaussianPDFReal 0 (1 / 2 : ℝ≥0) x * |x| ^ 3
          ≤ gaussianPDFReal 0 (1 / 2 : ℝ≥0) x * (1 + x ^ 4) :=
            mul_le_mul_of_nonneg_left hx3 hpdf_nn
        _ = gaussianPDFReal 0 (1 / 2 : ℝ≥0) x +
            (Real.pi)⁻¹.sqrt * (x ^ 4 * Real.exp (-x ^ 2)) := by rw [hpdf_eq]; ring
        _ ≤ gaussianPDFReal 0 (1 / 2 : ℝ≥0) x +
            (Real.pi)⁻¹.sqrt * (8 * Real.exp (-(x ^ 2 / 2))) := by gcongr
        _ = gaussianPDFReal 0 (1 / 2 : ℝ≥0) x +
            8 * (Real.pi)⁻¹.sqrt * Real.exp (-(x ^ 2 / 2)) := by ring
    have hint_lhs : Integrable (fun x => gaussianPDFReal 0 (1 / 2 : ℝ≥0) x * |x| ^ 3) volume := by
      have := (integrable_withDensity_iff (measurable_gaussianPDF 0 (1 / 2))
        (ae_of_all _ fun _ => gaussianPDF_lt_top)).mp
        (by rwa [← gaussianReal_of_var_ne_zero 0 hv])
      simpa [toReal_gaussianPDF, smul_eq_mul, mul_comm] using this
    have hint_pdf : Integrable (gaussianPDFReal 0 (1 / 2 : ℝ≥0)) volume :=
      integrable_gaussianPDFReal 0 (1 / 2 : ℝ≥0)
    have hint_exp : Integrable (fun x : ℝ => 8 * (Real.pi)⁻¹.sqrt * Real.exp (-(x ^ 2 / 2))) volume := by
      have h0 := (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul (8 * (Real.pi)⁻¹.sqrt)
      convert h0 using 1; ext x; congr 1; ring
    calc ∫ x, gaussianPDFReal 0 (1 / 2 : ℝ≥0) x * |x| ^ 3
        ≤ ∫ x, (gaussianPDFReal 0 (1 / 2 : ℝ≥0) x +
            8 * (Real.pi)⁻¹.sqrt * Real.exp (-(x ^ 2 / 2))) :=
          integral_mono hint_lhs (hint_pdf.add hint_exp) hpt
      _ = (∫ x, gaussianPDFReal 0 (1 / 2 : ℝ≥0) x) +
            8 * (Real.pi)⁻¹.sqrt * ∫ x, Real.exp (-(1 / 2 : ℝ) * x ^ 2) := by
          rw [integral_add hint_pdf hint_exp, integral_const_mul]
          congr 2; exact integral_congr_ae (ae_of_all _ fun x => congrArg Real.exp (by ring))
      _ = 1 + 8 * (Real.pi)⁻¹.sqrt * Real.sqrt (Real.pi / (1 / 2)) := by
          rw [integral_gaussianPDFReal_eq_one 0 hv, integral_gaussian]
      _ = 1 + 8 * Real.sqrt 2 := by
          rw [div_div_eq_mul_div, div_one, Real.sqrt_mul Real.pi_pos.le,
            Real.sqrt_inv, ← mul_assoc, mul_assoc 8, inv_mul_cancel₀ (Real.sqrt_pos.mpr Real.pi_pos).ne',
            mul_one]
      _ ≤ 15 := by
          have : Real.sqrt 2 ≤ 3 / 2 := by rw [Real.sqrt_le_iff]; norm_num
          linarith
  exact ⟨hint1, hint2, hint3, hmean, hvar, h3⟩

-- Sum of c_j * G_j has law gaussianReal 0 (1/2) when ∑ c_j^2 = 1
private lemma linear_comb_gaussian_half {m : ℕ} (c : Fin m → ℝ) (hsum : ∑ j, (c j) ^ 2 = 1) :
    let ν := gaussianReal 0 (1 / 2 : ℝ≥0)
    (Measure.pi fun _ : Fin m => ν.prod ν).map
      (fun w => (∑ j, c j * (w j).1, ∑ j, c j * (w j).2)) = ν.prod ν := by
  intro ν
  have hmeas : Measurable (fun w : Fin m → ℝ × ℝ => (∑ j, c j * (w j).1, ∑ j, c j * (w j).2)) := by
    fun_prop
  have hprob : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin m => ν.prod ν).map
        (fun w => (∑ j, c j * (w j).1, ∑ j, c j * (w j).2))) :=
    Measure.isProbabilityMeasure_map hmeas.aemeasurable
  have hpi_eq : (Measure.pi fun _ : Fin m => ν.prod ν).map
      (fun w => WithLp.toLp 2 (∑ j, c j * (w j).1, ∑ j, c j * (w j).2)) =
      (ν.prod ν).map (WithLp.toLp 2) := by
    refine Measure.ext_of_charFun ?_
    ext t
    set t1 := t.ofLp.1
    set t2 := t.ofLp.2
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop),
      charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    have hRHS : ∫ z : ℝ × ℝ, Complex.exp (((⟪WithLp.toLp 2 z, t⟫ : ℝ) : ℂ) * Complex.I) ∂(ν.prod ν) =
        Complex.exp (-((t1 ^ 2 + t2 ^ 2 : ℝ) : ℂ) / 4) := by
      have hinner : ∀ z : ℝ × ℝ, ⟪WithLp.toLp 2 z, t⟫ = z.1 * t1 + z.2 * t2 := fun z => by
        simp only [t1, t2, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]; ring
      simp_rw [hinner, Complex.ofReal_add, add_mul, Complex.exp_add]
      rw [integral_prod_mul (f := fun x : ℝ => Complex.exp ((x * t1 : ℝ) * Complex.I))
        (g := fun y : ℝ => Complex.exp ((y * t2 : ℝ) * Complex.I))]
      have hcf : ∀ s : ℝ, ∫ x : ℝ, Complex.exp ((x * s : ℝ) * Complex.I) ∂ν =
          Complex.exp (-((s ^ 2 : ℝ) : ℂ) / 4) := fun s => by
        have h := charFun_gaussianReal (μ := 0) (v := (1 / 2 : ℝ≥0)) s
        rw [charFun_apply_real] at h
        have heq : (fun x : ℝ => Complex.exp ((x * s : ℝ) * Complex.I)) =
            fun x : ℝ => Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I) := by
          ext x; push_cast; ring_nf
        rw [heq, h]
        push_cast; congr 1; ring
      rw [hcf t1, hcf t2, ← Complex.exp_add]
      push_cast; congr 1; ring
    have hLHS : ∫ w : Fin m → ℝ × ℝ,
        Complex.exp (((⟪WithLp.toLp 2 (∑ j, c j * (w j).1, ∑ j, c j * (w j).2), t⟫ : ℝ) : ℂ) * Complex.I)
        ∂(Measure.pi fun _ : Fin m => ν.prod ν) =
        Complex.exp (-((t1 ^ 2 + t2 ^ 2 : ℝ) : ℂ) / 4) := by
      have hinner : ∀ w : Fin m → ℝ × ℝ,
          ⟪WithLp.toLp 2 (∑ j, c j * (w j).1, ∑ j, c j * (w j).2), t⟫ =
          ∑ j, ((w j).1 * (c j * t1) + (w j).2 * (c j * t2)) := fun w => by
        simp only [t1, t2, WithLp.prod_inner_apply, RCLike.inner_apply, conj_trivial]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hinner, Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      rw [integral_fintype_prod_eq_prod (fun (j : Fin m) (z : ℝ × ℝ) =>
        Complex.exp (((z.1 * (c j * t1) + z.2 * (c j * t2) : ℝ) : ℂ) * Complex.I))]
      have hfac : ∀ j : Fin m,
          ∫ z : ℝ × ℝ, Complex.exp (((z.1 * (c j * t1) + z.2 * (c j * t2) : ℝ) : ℂ) * Complex.I)
            ∂(ν.prod ν) =
          Complex.exp (-(((c j) ^ 2 * (t1 ^ 2 + t2 ^ 2) : ℝ) : ℂ) / 4) := fun j => by
        simp_rw [Complex.ofReal_add, add_mul, Complex.exp_add]
        rw [integral_prod_mul (f := fun x : ℝ => Complex.exp ((x * (c j * t1) : ℝ) * Complex.I))
          (g := fun y : ℝ => Complex.exp ((y * (c j * t2) : ℝ) * Complex.I))]
        have hcf : ∀ s : ℝ, ∫ x : ℝ, Complex.exp ((x * s : ℝ) * Complex.I) ∂ν =
            Complex.exp (-((s ^ 2 : ℝ) : ℂ) / 4) := fun s => by
          have h := charFun_gaussianReal (μ := 0) (v := (1 / 2 : ℝ≥0)) s
          rw [charFun_apply_real] at h
          have heq : (fun x : ℝ => Complex.exp ((x * s : ℝ) * Complex.I)) =
              fun x : ℝ => Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I) := by
            ext x; push_cast; ring_nf
          rw [heq, h]; push_cast; congr 1; ring
        rw [hcf (c j * t1), hcf (c j * t2), ← Complex.exp_add]
        push_cast; congr 1; ring
      simp_rw [hfac, ← Complex.exp_sum]
      congr 1
      have hsum_c : ∑ j : Fin m, (-(((c j) ^ 2 * (t1 ^ 2 + t2 ^ 2) : ℝ) : ℂ) / 4) =
          -((((∑ j : Fin m, (c j) ^ 2) * (t1 ^ 2 + t2 ^ 2) : ℝ) : ℂ)) / 4 := by
        rw [← Finset.sum_div, Finset.sum_neg_distrib, ← Complex.ofReal_sum, ← Finset.sum_mul]
      rw [hsum_c, hsum, one_mul]
    rw [hLHS, hRHS]
  have heq_map : (Measure.pi fun _ : Fin m => ν.prod ν).map
      (fun w => WithLp.toLp 2 (∑ j, c j * (w j).1, ∑ j, c j * (w j).2)) =
      ((Measure.pi fun _ : Fin m => ν.prod ν).map
        (fun w => (∑ j, c j * (w j).1, ∑ j, c j * (w j).2))).map (WithLp.toLp 2) := by
    rw [Measure.map_map (by fun_prop) hmeas]; rfl
  rw [heq_map] at hpi_eq
  exact (MeasurableEquiv.toLp 2 (ℝ × ℝ)).map_measurableEquiv_injective hpi_eq

-- Single Lindeberg swap step for coordinate k < m
private lemma lindeberg_smoothDisk_step {m : ℕ} (c : Fin m → ℝ) (hc_nn : ∀ j, 0 ≤ c j)
    (s η : ℝ) (hs : 0 ≤ s) (hη0 : 0 < η) (hη1 : η ≤ 1) (k : ℕ) (hk : k < m) :
    let ν := gaussianReal 0 (1 / 2 : ℝ≥0)
    let μ0 : Measure (ℝ × (ℝ × ℝ)) := unif2pi.prod (ν.prod ν)
    let P : Measure (Fin m → ℝ × (ℝ × ℝ)) := Measure.pi fun _ => μ0
    let H : ℕ → (Fin m → ℝ × (ℝ × ℝ)) → ℝ × ℝ := fun r p =>
      (∑ j : Fin m, if j.val < r then c j * Real.cos (p j).1 else c j * (p j).2.1,
       ∑ j : Fin m, if j.val < r then c j * Real.sin (p j).1 else c j * (p j).2.2)
    |∫ p, smoothDisk s η (H (k + 1) p) ∂P - ∫ p, smoothDisk s η (H k p) ∂P| ≤
      4000000 * (1 + s) ^ (3 / 2 : ℝ) / η ^ 3 * (c ⟨k, hk⟩) ^ 3 := by
  intro ν μ0 P H
  have hcont_sd : Continuous (smoothDisk s η) := by
    unfold smoothDisk
    have hcb : Continuous bump := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_bump x).continuousAt
    exact hcb.comp (by fun_prop)
  have hsd_bdd : ∀ z : ℝ × ℝ, |smoothDisk s η z| ≤ 1 := fun z => by
    unfold smoothDisk
    have hb := bump_bounds ((z.1 ^ 2 + z.2 ^ 2 - s) / η)
    exact abs_le.mpr ⟨by linarith [hb.1], hb.2.1⟩
  have hgm := gaussian_half_moments
  let j₀ : Fin m := ⟨k, hk⟩
  let E : Finset (Fin m) := Finset.univ.erase j₀
  let J0 : Finset (Fin m) := {j₀}
  let S : (Fin m → ℝ × (ℝ × ℝ)) → ℝ × ℝ := fun p =>
    (∑ j ∈ E, if j.val < k then c j * Real.cos (p j).1 else c j * (p j).2.1,
     ∑ j ∈ E, if j.val < k then c j * Real.sin (p j).1 else c j * (p j).2.2)
  let U : (Fin m → ℝ × (ℝ × ℝ)) → ℝ × ℝ := fun p =>
    (c j₀ * Real.cos (p j₀).1, c j₀ * Real.sin (p j₀).1)
  let V : (Fin m → ℝ × (ℝ × ℝ)) → ℝ × ℝ := fun p =>
    (c j₀ * (p j₀).2.1, c j₀ * (p j₀).2.2)
  have hH_succ : ∀ p, H (k + 1) p = ((S p).1 + (U p).1, (S p).2 + (U p).2) := fun p => by
    ext
    · dsimp [H, S, U, E]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), if_pos (Nat.lt_succ_self k), add_comm]
      congr 1; refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j.val ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hiff : j.val < k + 1 ↔ j.val < k := by omega
      simp [hiff]
    · dsimp [H, S, U, E]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), if_pos (Nat.lt_succ_self k), add_comm]
      congr 1; refine Finset.sum_congr rfl fun j hj => ?_
      have hne : j.val ≠ k := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
      have hiff : j.val < k + 1 ↔ j.val < k := by omega
      simp [hiff]
  have hH_k : ∀ p, H k p = ((S p).1 + (V p).1, (S p).2 + (V p).2) := fun p => by
    ext
    · dsimp [H, S, V, E]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), if_neg (lt_irrefl k), add_comm]
    · dsimp [H, S, V, E]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀), if_neg (lt_irrefl k), add_comm]
  have hind_S_j0 : IndepFun S (fun p => p j₀) P := by
    have hall := iIndepFun_pi (X := fun (_ : Fin m) (q : ℝ × (ℝ × ℝ)) => q)
      (μ := fun _ => μ0) (fun _ => aemeasurable_id)
    have hdisj : Disjoint E J0 := by simp [E, J0]
    have hind_s := hall.indepFun_finset E J0 hdisj (fun j => measurable_pi_apply j)
    let fS : (E → ℝ × (ℝ × ℝ)) → ℝ × ℝ := fun q =>
      (∑ j ∈ E.attach, if j.1.val < k then c j.1 * Real.cos (q j).1 else c j.1 * (q j).2.1,
       ∑ j ∈ E.attach, if j.1.val < k then c j.1 * Real.sin (q j).1 else c j.1 * (q j).2.2)
    let f0 : (J0 → ℝ × (ℝ × ℝ)) → ℝ × (ℝ × ℝ) :=
      fun q => q ⟨j₀, Finset.mem_singleton_self _⟩
    have hfS_m : Measurable fS := by
      refine Measurable.prodMk ?_ ?_
      · exact Finset.measurable_sum _ fun j _ => by split_ifs <;> fun_prop
      · exact Finset.measurable_sum _ fun j _ => by split_ifs <;> fun_prop
    have hf0_m : Measurable f0 := measurable_pi_apply _
    have hSeq : S = fS ∘ (fun p (j : E) => p j.1) := by
      ext p
      · exact (Finset.sum_attach E (fun j => if j.val < k then c j * Real.cos (p j).1 else c j * (p j).2.1)).symm
      · exact (Finset.sum_attach E (fun j => if j.val < k then c j * Real.sin (p j).1 else c j * (p j).2.2)).symm
    have h0eq : (fun p : Fin m → ℝ × (ℝ × ℝ) => p j₀) = f0 ∘ (fun p (j : J0) => p j.1) := rfl
    rw [hSeq, h0eq]
    exact hind_s.comp hfS_m hf0_m
  let q0 : ℝ × ℝ → ℝ := fun a => (a.1 ^ 2 + a.2 ^ 2 - s) / η
  let A1 : ℝ × ℝ → ℝ := fun a => bump1 (q0 a) * (2 / η) * a.1
  let A2 : ℝ × ℝ → ℝ := fun a => bump1 (q0 a) * (2 / η) * a.2
  let B11 : ℝ × ℝ → ℝ := fun a => (bump2 (q0 a) * (4 / η ^ 2) * a.1 ^ 2 + bump1 (q0 a) * (2 / η)) / 2
  let B12 : ℝ × ℝ → ℝ := fun a => bump2 (q0 a) * (4 / η ^ 2) * a.1 * a.2
  let B22 : ℝ × ℝ → ℝ := fun a => (bump2 (q0 a) * (4 / η ^ 2) * a.2 ^ 2 + bump1 (q0 a) * (2 / η)) / 2
  have hcoeff_bdd : ∀ (a : ℝ × ℝ),
      |A1 a| ≤ 2400 * Real.sqrt (1 + s) / η ∧
      |A2 a| ≤ 2400 * Real.sqrt (1 + s) / η ∧
      |B11 a| ≤ 12000 * (1 + s) / η ^ 2 + 1200 / η ∧
      |B12 a| ≤ 24000 * (1 + s) / η ^ 2 ∧
      |B22 a| ≤ 12000 * (1 + s) / η ^ 2 + 1200 / η := by
    intro a
    by_cases hqa : q0 a ≤ 0 ∨ 1 ≤ q0 a
    · have h1 : bump1 (q0 a) = 0 := by
        unfold bump1
        rcases hqa with h | h
        · rw [if_pos h]
        · rw [if_neg (by linarith), if_pos h]
      have h2 : bump2 (q0 a) = 0 := by
        unfold bump2
        rcases hqa with h | h
        · rw [if_pos h]
        · rw [if_neg (by linarith), if_pos h]
      simp only [A1, A2, B11, B12, B22, h1, h2, zero_mul, add_zero, zero_div, abs_zero]
      refine ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩
    · push Not at hqa
      have hrad : a.1 ^ 2 + a.2 ^ 2 ≤ 1 + s := by
        have := (div_lt_one hη0).mp hqa.2; linarith
      have ha1 : |a.1| ≤ Real.sqrt (1 + s) :=
        abs_le_of_sq_le_sq (by rw [Real.sq_sqrt (by linarith)]; nlinarith [sq_nonneg a.2])
          (Real.sqrt_nonneg _)
      have ha2 : |a.2| ≤ Real.sqrt (1 + s) :=
        abs_le_of_sq_le_sq (by rw [Real.sq_sqrt (by linarith)]; nlinarith [sq_nonneg a.1])
          (Real.sqrt_nonneg _)
      have hb := bump_bounds (q0 a)
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · dsimp [A1]
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / η)]
        calc |bump1 (q0 a)| * (2 / η) * |a.1| ≤ 1200 * (2 / η) * Real.sqrt (1 + s) := by
              gcongr; exact hb.2.2.1
          _ = 2400 * Real.sqrt (1 + s) / η := by ring
      · dsimp [A2]
        rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 2 / η)]
        calc |bump1 (q0 a)| * (2 / η) * |a.2| ≤ 1200 * (2 / η) * Real.sqrt (1 + s) := by
              gcongr; exact hb.2.2.1
          _ = 2400 * Real.sqrt (1 + s) / η := by ring
      · dsimp [B11]
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc |bump2 (q0 a) * (4 / η ^ 2) * a.1 ^ 2 + bump1 (q0 a) * (2 / η)| / 2
            ≤ (|bump2 (q0 a) * (4 / η ^ 2) * a.1 ^ 2| + |bump1 (q0 a) * (2 / η)|) / 2 :=
              div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
          _ ≤ (6000 * (4 / η ^ 2) * (1 + s) + 1200 * (2 / η)) / 2 := by
              apply div_le_div_of_nonneg_right _ (by norm_num)
              apply add_le_add
              · rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 / η ^ 2),
                  abs_of_nonneg (sq_nonneg a.1)]
                have hsq1 : a.1 ^ 2 ≤ 1 + s := by nlinarith [sq_nonneg a.2]
                gcongr; exact hb.2.2.2.1
              · rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / η)]
                gcongr; exact hb.2.2.1
          _ = 12000 * (1 + s) / η ^ 2 + 1200 / η := by ring
      · dsimp [B12]
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 / η ^ 2)]
        have h12 : |a.1| * |a.2| ≤ 1 + s := by
          have := mul_le_mul ha1 ha2 (abs_nonneg _) (Real.sqrt_nonneg _)
          rwa [Real.mul_self_sqrt (by linarith)] at this
        calc |bump2 (q0 a)| * (4 / η ^ 2) * |a.1| * |a.2|
            = |bump2 (q0 a)| * (4 / η ^ 2) * (|a.1| * |a.2|) := by ring
          _ ≤ 6000 * (4 / η ^ 2) * (1 + s) := by gcongr; exact hb.2.2.2.1
          _ = 24000 * (1 + s) / η ^ 2 := by ring
      · dsimp [B22]
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        calc |bump2 (q0 a) * (4 / η ^ 2) * a.2 ^ 2 + bump1 (q0 a) * (2 / η)| / 2
            ≤ (|bump2 (q0 a) * (4 / η ^ 2) * a.2 ^ 2| + |bump1 (q0 a) * (2 / η)|) / 2 :=
              div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
          _ ≤ (6000 * (4 / η ^ 2) * (1 + s) + 1200 * (2 / η)) / 2 := by
              apply div_le_div_of_nonneg_right _ (by norm_num)
              apply add_le_add
              · rw [abs_mul, abs_mul, abs_of_pos (by positivity : 0 < 4 / η ^ 2),
                  abs_of_nonneg (sq_nonneg a.2)]
                have hsq2 : a.2 ^ 2 ≤ 1 + s := by nlinarith [sq_nonneg a.1]
                gcongr; exact hb.2.2.2.1
              · rw [abs_mul, abs_of_pos (by positivity : 0 < 2 / η)]
                gcongr; exact hb.2.2.1
          _ = 12000 * (1 + s) / η ^ 2 + 1200 / η := by ring
  let Tpoly : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun a u =>
    smoothDisk s η a + A1 a * u.1 + A2 a * u.2 +
    B11 a * u.1 ^ 2 + B12 a * (u.1 * u.2) + B22 a * u.2 ^ 2
  have hT_eq : ∀ a u : ℝ × ℝ,
      Tpoly a u = smoothDisk s η a +
        bump1 (q0 a) * (2 / η) * (a.1 * u.1 + a.2 * u.2) +
        (bump2 (q0 a) * (4 / η ^ 2) * (a.1 * u.1 + a.2 * u.2) ^ 2 +
          bump1 (q0 a) * (2 / η) * (u.1 ^ 2 + u.2 ^ 2)) / 2 := fun a u => by
    dsimp [Tpoly, A1, A2, B11, B12, B22]; ring
  have hmp_j0 : MeasurePreserving (fun p : Fin m → ℝ × (ℝ × ℝ) => p j₀) P μ0 :=
    measurePreserving_eval (fun _ => μ0) j₀
  have hmp_th : MeasurePreserving (fun p : Fin m → ℝ × (ℝ × ℝ) => (p j₀).1) P unif2pi :=
    measurePreserving_fst.comp hmp_j0
  have hmp_w1 : MeasurePreserving (fun p : Fin m → ℝ × (ℝ × ℝ) => (p j₀).2.1) P ν :=
    (measurePreserving_fst.comp measurePreserving_snd).comp hmp_j0
  have hmp_w2 : MeasurePreserving (fun p : Fin m → ℝ × (ℝ × ℝ) => (p j₀).2.2) P ν :=
    (measurePreserving_snd.comp measurePreserving_snd).comp hmp_j0
  have hmp_w : MeasurePreserving (fun p : Fin m → ℝ × (ℝ × ℝ) => (p j₀).2) P (ν.prod ν) :=
    measurePreserving_snd.comp hmp_j0
  have hU1_int : Integrable (fun p => (U p).1) P :=
    Integrable.of_bound (by fun_prop) |c j₀| (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; dsimp [U]; rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  have hU2_int : Integrable (fun p => (U p).2) P :=
    Integrable.of_bound (by fun_prop) |c j₀| (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; dsimp [U]; rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
  have hU11_int : Integrable (fun p => (U p).1 ^ 2) P :=
    Integrable.of_bound (by fun_prop) ((c j₀) ^ 2) (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; dsimp [U]; rw [abs_of_nonneg (sq_nonneg _), mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _)
        (by nlinarith [Real.cos_sq_add_sin_sq (p j₀).1, sq_nonneg (Real.sin (p j₀).1)]))
  have hU22_int : Integrable (fun p => (U p).2 ^ 2) P :=
    Integrable.of_bound (by fun_prop) ((c j₀) ^ 2) (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; dsimp [U]; rw [abs_of_nonneg (sq_nonneg _), mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _)
        (by nlinarith [Real.cos_sq_add_sin_sq (p j₀).1, sq_nonneg (Real.cos (p j₀).1)]))
  have hU12_int : Integrable (fun p => (U p).1 * (U p).2) P :=
    Integrable.of_bound (by fun_prop) ((c j₀) ^ 2) (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; dsimp [U]
      calc |c j₀ * Real.cos (p j₀).1 * (c j₀ * Real.sin (p j₀).1)|
          = (c j₀) ^ 2 * (|Real.cos (p j₀).1| * |Real.sin (p j₀).1|) := by
            rw [show c j₀ * Real.cos (p j₀).1 * (c j₀ * Real.sin (p j₀).1) =
              (c j₀) ^ 2 * (Real.cos (p j₀).1 * Real.sin (p j₀).1) by ring,
              abs_mul, abs_of_nonneg (sq_nonneg _), abs_mul]
        _ ≤ (c j₀) ^ 2 * (1 * 1) := by gcongr; exact Real.abs_cos_le_one _; exact Real.abs_sin_le_one _
        _ = (c j₀) ^ 2 := by ring)
  have hV1_int : Integrable (fun p => (V p).1) P :=
    (hmp_w1.integrable_comp_of_integrable hgm.1).const_mul (c j₀)
  have hV2_int : Integrable (fun p => (V p).2) P :=
    (hmp_w2.integrable_comp_of_integrable hgm.1).const_mul (c j₀)
  have hV11_int : Integrable (fun p => (V p).1 ^ 2) P := by
    have : (fun p => (V p).1 ^ 2) = fun p => (c j₀) ^ 2 * ((p j₀).2.1) ^ 2 := by ext p; dsimp [V]; ring
    rw [this]; exact (hmp_w1.integrable_comp_of_integrable hgm.2.1).const_mul ((c j₀) ^ 2)
  have hV22_int : Integrable (fun p => (V p).2 ^ 2) P := by
    have : (fun p => (V p).2 ^ 2) = fun p => (c j₀) ^ 2 * ((p j₀).2.2) ^ 2 := by ext p; dsimp [V]; ring
    rw [this]; exact (hmp_w2.integrable_comp_of_integrable hgm.2.1).const_mul ((c j₀) ^ 2)
  have hV12_int : Integrable (fun p => (V p).1 * (V p).2) P := by
    have hprod_int : Integrable (fun z : ℝ × ℝ => z.1 * z.2) (ν.prod ν) := hgm.1.mul_prod hgm.1
    have : (fun p => (V p).1 * (V p).2) = fun p => (c j₀) ^ 2 * ((p j₀).2.1 * (p j₀).2.2) := by
      ext p; dsimp [V]; ring
    rw [this]; exact (hmp_w.integrable_comp_of_integrable hprod_int).const_mul ((c j₀) ^ 2)
  have hm1 : ∫ p, (U p).1 ∂P = ∫ p, (V p).1 ∂P := by
    dsimp [U, V]
    rw [integral_const_mul, integral_const_mul,
      mp_integral_comp hmp_th (g := Real.cos) (by fun_prop),
      mp_integral_comp hmp_w1 (g := fun x => x) (by fun_prop),
      integral_cos_unif2pi, hgm.2.2.2.1]
  have hm2 : ∫ p, (U p).2 ∂P = ∫ p, (V p).2 ∂P := by
    dsimp [U, V]
    rw [integral_const_mul, integral_const_mul,
      mp_integral_comp hmp_th (g := Real.sin) (by fun_prop),
      mp_integral_comp hmp_w2 (g := fun x => x) (by fun_prop),
      integral_sin_unif2pi, hgm.2.2.2.1]
  have hm11 : ∫ p, (U p).1 ^ 2 ∂P = ∫ p, (V p).1 ^ 2 ∂P := by
    have h1 : (fun p => (U p).1 ^ 2) = fun p => (c j₀) ^ 2 * (Real.cos (p j₀).1) ^ 2 := by ext p; dsimp [U]; ring
    have h2 : (fun p => (V p).1 ^ 2) = fun p => (c j₀) ^ 2 * ((p j₀).2.1) ^ 2 := by ext p; dsimp [V]; ring
    rw [h1, h2, integral_const_mul, integral_const_mul,
      mp_integral_comp hmp_th (g := fun x => (Real.cos x) ^ 2) (by fun_prop),
      mp_integral_comp hmp_w1 (g := fun x => x ^ 2) (by fun_prop),
      integral_cos_sq_unif2pi, hgm.2.2.2.2.1]
  have hm22 : ∫ p, (U p).2 ^ 2 ∂P = ∫ p, (V p).2 ^ 2 ∂P := by
    have h1 : (fun p => (U p).2 ^ 2) = fun p => (c j₀) ^ 2 * (Real.sin (p j₀).1) ^ 2 := by ext p; dsimp [U]; ring
    have h2 : (fun p => (V p).2 ^ 2) = fun p => (c j₀) ^ 2 * ((p j₀).2.2) ^ 2 := by ext p; dsimp [V]; ring
    rw [h1, h2, integral_const_mul, integral_const_mul,
      mp_integral_comp hmp_th (g := fun x => (Real.sin x) ^ 2) (by fun_prop),
      mp_integral_comp hmp_w2 (g := fun x => x ^ 2) (by fun_prop),
      integral_sin_sq_unif2pi, hgm.2.2.2.2.1]
  have hm12 : ∫ p, (U p).1 * (U p).2 ∂P = ∫ p, (V p).1 * (V p).2 ∂P := by
    have h1 : (fun p => (U p).1 * (U p).2) = fun p => (c j₀) ^ 2 * (Real.cos (p j₀).1 * Real.sin (p j₀).1) := by
      ext p; dsimp [U]; ring
    have h2 : (fun p => (V p).1 * (V p).2) = fun p => (c j₀) ^ 2 * ((p j₀).2.1 * (p j₀).2.2) := by
      ext p; dsimp [V]; ring
    rw [h1, h2, integral_const_mul, integral_const_mul,
      mp_integral_comp hmp_th (g := fun x => Real.cos x * Real.sin x) (by fun_prop),
      mp_integral_comp hmp_w (g := fun z : ℝ × ℝ => z.1 * z.2) (by fun_prop),
      integral_cos_mul_sin_unif2pi,
      integral_prod_mul (f := fun x : ℝ => x) (g := fun y : ℝ => y), hgm.2.2.2.1]
    ring
  have hS_m : Measurable S := by
    refine Measurable.prodMk ?_ ?_
    · exact Finset.measurable_sum _ fun j _ => by split_ifs <;> fun_prop
    · exact Finset.measurable_sum _ fun j _ => by split_ifs <;> fun_prop
  have hH_m : ∀ r : ℕ, Measurable (H r) := fun r => by
    refine Measurable.prodMk ?_ ?_
    · exact Finset.measurable_sum _ fun j _ => by split_ifs <;> fun_prop
    · exact Finset.measurable_sum _ fun j _ => by split_ifs <;> fun_prop
  have hmul_eq : ∀ (f : ℝ × ℝ → ℝ) (hf_m : Measurable f) (M : ℝ) (hf_b : ∀ a, |f a| ≤ M)
      (g1 g2 : (ℝ × (ℝ × ℝ)) → ℝ) (hg1 : Measurable g1) (hg2 : Measurable g2)
      (_hi1 : Integrable (fun p => g1 (p j₀)) P) (_hi2 : Integrable (fun p => g2 (p j₀)) P)
      (heq : ∫ p, g1 (p j₀) ∂P = ∫ p, g2 (p j₀) ∂P),
      Integrable (fun p => f (S p) * g1 (p j₀)) P ∧
      Integrable (fun p => f (S p) * g2 (p j₀)) P ∧
      ∫ p, f (S p) * g1 (p j₀) ∂P = ∫ p, f (S p) * g2 (p j₀) ∂P := by
    intro f hf_m M hf_b g1 g2 hg1 hg2 hi1 hi2 heq
    have hfs_m : Measurable (fun p => f (S p)) := hf_m.comp hS_m
    have h1 : Integrable (fun p => f (S p) * g1 (p j₀)) P :=
      hi1.bdd_mul hfs_m.aestronglyMeasurable (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hf_b _)
    have h2 : Integrable (fun p => f (S p) * g2 (p j₀)) P :=
      hi2.bdd_mul hfs_m.aestronglyMeasurable (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hf_b _)
    have hind1 : IndepFun (fun p => f (S p)) (fun p => g1 (p j₀)) P := hind_S_j0.comp hf_m hg1
    have hind2 : IndepFun (fun p => f (S p)) (fun p => g2 (p j₀)) P := hind_S_j0.comp hf_m hg2
    refine ⟨h1, h2, ?_⟩
    rw [hind1.integral_fun_mul_eq_mul_integral hfs_m.aestronglyMeasurable (hg1.comp (by fun_prop)).aestronglyMeasurable,
      hind2.integral_fun_mul_eq_mul_integral hfs_m.aestronglyMeasurable (hg2.comp (by fun_prop)).aestronglyMeasurable,
      heq]
  have hc1 : Continuous bump1 := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_bump1 x).continuousAt
  have hc2 : Continuous bump2 := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_bump2 x).continuousAt
  have hA1_m : Measurable A1 := ((hc1.comp (by fun_prop)).mul continuous_const).mul continuous_fst |>.measurable
  have hA2_m : Measurable A2 := ((hc1.comp (by fun_prop)).mul continuous_const).mul continuous_snd |>.measurable
  have hB11_m : Measurable B11 :=
    ((((hc2.comp (by fun_prop)).mul continuous_const).mul (continuous_fst.pow 2)).add
      ((hc1.comp (by fun_prop)).mul continuous_const)).div_const 2 |>.measurable
  have hB12_m : Measurable B12 :=
    (((hc2.comp (by fun_prop)).mul continuous_const).mul continuous_fst).mul continuous_snd |>.measurable
  have hB22_m : Measurable B22 :=
    ((((hc2.comp (by fun_prop)).mul continuous_const).mul (continuous_snd.pow 2)).add
      ((hc1.comp (by fun_prop)).mul continuous_const)).div_const 2 |>.measurable
  have hEq1 := hmul_eq A1 hA1_m _ (fun a => (hcoeff_bdd a).1)
    (fun q => c j₀ * Real.cos q.1) (fun q => c j₀ * q.2.1) (by fun_prop) (by fun_prop) hU1_int hV1_int hm1
  have hEq2 := hmul_eq A2 hA2_m _ (fun a => (hcoeff_bdd a).2.1)
    (fun q => c j₀ * Real.sin q.1) (fun q => c j₀ * q.2.2) (by fun_prop) (by fun_prop) hU2_int hV2_int hm2
  have hEq11 := hmul_eq B11 hB11_m _ (fun a => (hcoeff_bdd a).2.2.1)
    (fun q => (c j₀ * Real.cos q.1) ^ 2) (fun q => (c j₀ * q.2.1) ^ 2) (by fun_prop) (by fun_prop) hU11_int hV11_int hm11
  have hEq12 := hmul_eq B12 hB12_m _ (fun a => (hcoeff_bdd a).2.2.2.1)
    (fun q => (c j₀ * Real.cos q.1) * (c j₀ * Real.sin q.1))
    (fun q => (c j₀ * q.2.1) * (c j₀ * q.2.2)) (by fun_prop) (by fun_prop) hU12_int hV12_int hm12
  have hEq22 := hmul_eq B22 hB22_m _ (fun a => (hcoeff_bdd a).2.2.2.2)
    (fun q => (c j₀ * Real.sin q.1) ^ 2) (fun q => (c j₀ * q.2.2) ^ 2) (by fun_prop) (by fun_prop) hU22_int hV22_int hm22
  have hsdS_int : Integrable (fun p => smoothDisk s η (S p)) P :=
    Integrable.of_bound (hcont_sd.measurable.comp hS_m).aestronglyMeasurable 1
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hsd_bdd _)
  have hsdSU_int : Integrable (fun p => smoothDisk s η (H (k + 1) p)) P :=
    Integrable.of_bound (hcont_sd.measurable.comp (hH_m (k + 1))).aestronglyMeasurable 1
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hsd_bdd _)
  have hsdSV_int : Integrable (fun p => smoothDisk s η (H k p)) P :=
    Integrable.of_bound (hcont_sd.measurable.comp (hH_m k)).aestronglyMeasurable 1
      (ae_of_all _ fun p => by rw [Real.norm_eq_abs]; exact hsd_bdd _)
  have hTU_int : Integrable (fun p => Tpoly (S p) (U p)) P :=
    ((((hsdS_int.add hEq1.1).add hEq2.1).add hEq11.1).add hEq12.1).add hEq22.1
  have hTV_int : Integrable (fun p => Tpoly (S p) (V p)) P :=
    ((((hsdS_int.add hEq1.2.1).add hEq2.2.1).add hEq11.2.1).add hEq12.2.1).add hEq22.2.1
  have hTU_eq_TV : ∫ p, Tpoly (S p) (U p) ∂P = ∫ p, Tpoly (S p) (V p) ∂P := by
    have hsplit : ∀ {f0 f1 f2 f3 f4 f5 : (Fin m → ℝ × (ℝ × ℝ)) → ℝ},
        Integrable f0 P → Integrable f1 P → Integrable f2 P →
        Integrable f3 P → Integrable f4 P → Integrable f5 P →
        ∫ p, (f0 p + f1 p + f2 p + f3 p + f4 p + f5 p) ∂P =
        ∫ p, f0 p ∂P + ∫ p, f1 p ∂P + ∫ p, f2 p ∂P + ∫ p, f3 p ∂P + ∫ p, f4 p ∂P + ∫ p, f5 p ∂P := by
      intro f0 f1 f2 f3 f4 f5 i0 i1 i2 i3 i4 i5
      have i01 : Integrable (fun p => f0 p + f1 p) P := i0.add i1
      have i02 : Integrable (fun p => f0 p + f1 p + f2 p) P := i01.add i2
      have i03 : Integrable (fun p => f0 p + f1 p + f2 p + f3 p) P := i02.add i3
      have i04 : Integrable (fun p => f0 p + f1 p + f2 p + f3 p + f4 p) P := i03.add i4
      rw [integral_add i04 i5, integral_add i03 i4, integral_add i02 i3, integral_add i01 i2, integral_add i0 i1]
    dsimp only [Tpoly, U, V]
    rw [hsplit hsdS_int hEq1.1 hEq2.1 hEq11.1 hEq12.1 hEq22.1,
      hsplit hsdS_int hEq1.2.1 hEq2.2.1 hEq11.2.1 hEq12.2.1 hEq22.2.1,
      hEq1.2.2, hEq2.2.2, hEq11.2.2, hEq12.2.2, hEq22.2.2]
  let K := 120000 * (1 + s) ^ (3 / 2 : ℝ) / η ^ 3
  have hK_nn : 0 ≤ K := by positivity
  have hU3_int : Integrable (fun p => |(U p).1| ^ 3 + |(U p).2| ^ 3) P :=
    Integrable.of_bound (by fun_prop) (2 * (c j₀) ^ 3) (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs]; dsimp [U]; rw [abs_of_nonneg (by positivity)]
      have h1 : |c j₀ * Real.cos (p j₀).1| ≤ c j₀ := by
        rw [abs_mul, abs_of_nonneg (hc_nn j₀)]
        exact mul_le_of_le_one_right (hc_nn j₀) (Real.abs_cos_le_one _)
      have h2 : |c j₀ * Real.sin (p j₀).1| ≤ c j₀ := by
        rw [abs_mul, abs_of_nonneg (hc_nn j₀)]
        exact mul_le_of_le_one_right (hc_nn j₀) (Real.abs_sin_le_one _)
      linarith [pow_le_pow_left₀ (abs_nonneg _) h1 3, pow_le_pow_left₀ (abs_nonneg _) h2 3])
  have hV3_1 : Integrable (fun p => |(V p).1| ^ 3) P := by
    have heq1 : (fun p => |(V p).1| ^ 3) = fun p => (c j₀) ^ 3 * |(p j₀).2.1| ^ 3 := by
      ext p; dsimp [V]; rw [abs_mul, abs_of_nonneg (hc_nn j₀), mul_pow]
    rw [heq1]; exact (hmp_w1.integrable_comp_of_integrable hgm.2.2.1).const_mul ((c j₀) ^ 3)
  have hV3_2 : Integrable (fun p => |(V p).2| ^ 3) P := by
    have heq2 : (fun p => |(V p).2| ^ 3) = fun p => (c j₀) ^ 3 * |(p j₀).2.2| ^ 3 := by
      ext p; dsimp [V]; rw [abs_mul, abs_of_nonneg (hc_nn j₀), mul_pow]
    rw [heq2]; exact (hmp_w2.integrable_comp_of_integrable hgm.2.2.1).const_mul ((c j₀) ^ 3)
  have hV3_int : Integrable (fun p => |(V p).1| ^ 3 + |(V p).2| ^ 3) P := hV3_1.add hV3_2
  have hRU : |∫ p, (smoothDisk s η (H (k + 1) p) - Tpoly (S p) (U p)) ∂P| ≤
      K * (2 * (c j₀) ^ 3) := by
    calc |∫ p, (smoothDisk s η (H (k + 1) p) - Tpoly (S p) (U p)) ∂P|
        ≤ ∫ p, |smoothDisk s η (H (k + 1) p) - Tpoly (S p) (U p)| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ p, K * (|(U p).1| ^ 3 + |(U p).2| ^ 3) ∂P := by
          refine integral_mono (hsdSU_int.sub hTU_int).abs (hU3_int.const_mul K) fun p => ?_
          rw [hH_succ p, hT_eq (S p) (U p)]
          exact smoothDisk_taylor s η hs hη0 hη1 (S p) (U p)
      _ ≤ ∫ _p, K * (2 * (c j₀) ^ 3) ∂P := by
          refine integral_mono (hU3_int.const_mul K) (integrable_const _) fun p => ?_
          apply mul_le_mul_of_nonneg_left _ hK_nn
          dsimp [U]
          have h1 : |c j₀ * Real.cos (p j₀).1| ≤ c j₀ := by
            rw [abs_mul, abs_of_nonneg (hc_nn j₀)]
            exact mul_le_of_le_one_right (hc_nn j₀) (Real.abs_cos_le_one _)
          have h2 : |c j₀ * Real.sin (p j₀).1| ≤ c j₀ := by
            rw [abs_mul, abs_of_nonneg (hc_nn j₀)]
            exact mul_le_of_le_one_right (hc_nn j₀) (Real.abs_sin_le_one _)
          linarith [pow_le_pow_left₀ (abs_nonneg _) h1 3, pow_le_pow_left₀ (abs_nonneg _) h2 3]
      _ = K * (2 * (c j₀) ^ 3) := by simp
  have hRV : |∫ p, (smoothDisk s η (H k p) - Tpoly (S p) (V p)) ∂P| ≤
      K * (30 * (c j₀) ^ 3) := by
    calc |∫ p, (smoothDisk s η (H k p) - Tpoly (S p) (V p)) ∂P|
        ≤ ∫ p, |smoothDisk s η (H k p) - Tpoly (S p) (V p)| ∂P :=
          abs_integral_le_integral_abs
      _ ≤ ∫ p, K * (|(V p).1| ^ 3 + |(V p).2| ^ 3) ∂P := by
          refine integral_mono (hsdSV_int.sub hTV_int).abs (hV3_int.const_mul K) fun p => ?_
          rw [hH_k p, hT_eq (S p) (V p)]
          exact smoothDisk_taylor s η hs hη0 hη1 (S p) (V p)
      _ = K * (∫ p, |(V p).1| ^ 3 ∂P + ∫ p, |(V p).2| ^ 3 ∂P) := by
          rw [integral_const_mul, integral_add hV3_1 hV3_2]
      _ ≤ K * (30 * (c j₀) ^ 3) := by
          apply mul_le_mul_of_nonneg_left _ hK_nn
          have h1 : ∫ p, |(V p).1| ^ 3 ∂P ≤ 15 * (c j₀) ^ 3 := by
            have heq1 : (fun p => |(V p).1| ^ 3) = fun p => (c j₀) ^ 3 * |(p j₀).2.1| ^ 3 := by
              ext p; dsimp [V]; rw [abs_mul, abs_of_nonneg (hc_nn j₀), mul_pow]
            rw [heq1, integral_const_mul, mp_integral_comp hmp_w1 (g := fun x : ℝ => |x| ^ 3) (by fun_prop)]
            have := hgm.2.2.2.2.2
            nlinarith [pow_nonneg (hc_nn j₀) 3]
          have h2 : ∫ p, |(V p).2| ^ 3 ∂P ≤ 15 * (c j₀) ^ 3 := by
            have heq2 : (fun p => |(V p).2| ^ 3) = fun p => (c j₀) ^ 3 * |(p j₀).2.2| ^ 3 := by
              ext p; dsimp [V]; rw [abs_mul, abs_of_nonneg (hc_nn j₀), mul_pow]
            rw [heq2, integral_const_mul, mp_integral_comp hmp_w2 (g := fun x : ℝ => |x| ^ 3) (by fun_prop)]
            have := hgm.2.2.2.2.2
            nlinarith [pow_nonneg (hc_nn j₀) 3]
          linarith
  have hdiff : ∫ p, smoothDisk s η (H (k + 1) p) ∂P - ∫ p, smoothDisk s η (H k p) ∂P =
      ∫ p, (smoothDisk s η (H (k + 1) p) - Tpoly (S p) (U p)) ∂P -
      ∫ p, (smoothDisk s η (H k p) - Tpoly (S p) (V p)) ∂P := by
    rw [integral_sub hsdSU_int hTU_int, integral_sub hsdSV_int hTV_int, hTU_eq_TV]; ring
  rw [hdiff]
  calc |∫ p, (smoothDisk s η (H (k + 1) p) - Tpoly (S p) (U p)) ∂P -
        ∫ p, (smoothDisk s η (H k p) - Tpoly (S p) (V p)) ∂P|
      ≤ |∫ p, (smoothDisk s η (H (k + 1) p) - Tpoly (S p) (U p)) ∂P| +
        |∫ p, (smoothDisk s η (H k p) - Tpoly (S p) (V p)) ∂P| := abs_sub _ _
    _ ≤ K * (2 * (c j₀) ^ 3) + K * (30 * (c j₀) ^ 3) := add_le_add hRU hRV
    _ = 3840000 * ((1 + s) ^ (3 / 2 : ℝ) / η ^ 3 * (c j₀) ^ 3) := by dsimp [K]; ring
    _ ≤ 4000000 * ((1 + s) ^ (3 / 2 : ℝ) / η ^ 3 * (c j₀) ^ 3) := by
        have hnn : 0 ≤ (1 + s) ^ (3 / 2 : ℝ) / η ^ 3 * (c j₀) ^ 3 := by
          have := hc_nn j₀; positivity
        linarith
    _ = 4000000 * (1 + s) ^ (3 / 2 : ℝ) / η ^ 3 * (c j₀) ^ 3 := by ring

-- Lindeberg smooth disk comparison on Fin m using a single Measure.pi
private lemma lindeberg_smoothDisk {m : ℕ} (c : Fin m → ℝ) (hc_nn : ∀ j, 0 ≤ c j)
    (hsum : ∑ j, (c j) ^ 2 = 1) {ρ : ℝ} (hρ : ∀ j, c j ≤ ρ)
    (s η : ℝ) (hs : 0 ≤ s) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    let Pθ := Measure.pi fun _ : Fin m => unif2pi
    let ν := gaussianReal 0 (1 / 2 : ℝ≥0)
    |∫ θ, smoothDisk s η (∑ j, c j * Real.cos (θ j), ∑ j, c j * Real.sin (θ j)) ∂Pθ -
      ∫ z, smoothDisk s η z ∂(ν.prod ν)| ≤
      4000000 * (1 + s) ^ (3 / 2 : ℝ) / η ^ 3 * ρ := by
  intro Pθ ν
  let μ0 : Measure (ℝ × (ℝ × ℝ)) := unif2pi.prod (ν.prod ν)
  let P : Measure (Fin m → ℝ × (ℝ × ℝ)) := Measure.pi fun _ => μ0
  let H : ℕ → (Fin m → ℝ × (ℝ × ℝ)) → ℝ × ℝ := fun k p =>
    (∑ j : Fin m, if j.val < k then c j * Real.cos (p j).1 else c j * (p j).2.1,
     ∑ j : Fin m, if j.val < k then c j * Real.sin (p j).1 else c j * (p j).2.2)
  have hcont_sd : Continuous (smoothDisk s η) := by
    unfold smoothDisk
    have hcb : Continuous bump := continuous_iff_continuousAt.mpr fun x => (hasDerivAt_bump x).continuousAt
    exact hcb.comp (by fun_prop)
  have hmap_fst : P.map (fun p : Fin m → ℝ × (ℝ × ℝ) => fun j => (p j).1) = Pθ := by
    have h1 := Measure.pi_map_pi (μ := fun _ : Fin m => μ0)
      (f := fun (_ : Fin m) (q : ℝ × (ℝ × ℝ)) => q.1) (fun _ => measurable_fst.aemeasurable)
    simp only [μ0, measurePreserving_fst.map_eq] at h1
    exact h1
  have hmap_snd : P.map (fun p : Fin m → ℝ × (ℝ × ℝ) => fun j => (p j).2) =
      Measure.pi fun _ : Fin m => ν.prod ν := by
    have h1 := Measure.pi_map_pi (μ := fun _ : Fin m => μ0)
      (f := fun (_ : Fin m) (q : ℝ × (ℝ × ℝ)) => q.2) (fun _ => measurable_snd.aemeasurable)
    simp only [μ0, measurePreserving_snd.map_eq] at h1
    exact h1
  have hm_fst_pi : Measurable (fun p : Fin m → ℝ × (ℝ × ℝ) => fun j => (p j).1) :=
    measurable_pi_lambda _ fun j => measurable_fst.comp (measurable_pi_apply j)
  have hm_snd_pi : Measurable (fun p : Fin m → ℝ × (ℝ × ℝ) => fun j => (p j).2) :=
    measurable_pi_lambda _ fun j => measurable_snd.comp (measurable_pi_apply j)
  have hmp_fst : MeasurePreserving (fun p : Fin m → ℝ × (ℝ × ℝ) => fun j => (p j).1) P Pθ :=
    ⟨hm_fst_pi, hmap_fst⟩
  have hmp_snd : MeasurePreserving (fun p : Fin m → ℝ × (ℝ × ℝ) => fun j => (p j).2) P
      (Measure.pi fun _ : Fin m => ν.prod ν) := ⟨hm_snd_pi, hmap_snd⟩
  have hHm : ∫ p, smoothDisk s η (H m p) ∂P =
      ∫ θ, smoothDisk s η (∑ j, c j * Real.cos (θ j), ∑ j, c j * Real.sin (θ j)) ∂Pθ := by
    have heq : ∀ p, H m p = (∑ j, c j * Real.cos (p j).1, ∑ j, c j * Real.sin (p j).1) := fun p => by
      simp [H, Fin.is_lt]
    simp_rw [heq]
    have hg_cont : Continuous (fun θ : Fin m → ℝ =>
        smoothDisk s η (∑ j, c j * Real.cos (θ j), ∑ j, c j * Real.sin (θ j))) :=
      hcont_sd.comp (Continuous.prodMk
        (continuous_finsetSum _ fun j _ => continuous_const.mul (Real.continuous_cos.comp (continuous_apply j)))
        (continuous_finsetSum _ fun j _ => continuous_const.mul (Real.continuous_sin.comp (continuous_apply j))))
    exact mp_integral_comp hmp_fst hg_cont.aestronglyMeasurable
  have hH0 : ∫ p, smoothDisk s η (H 0 p) ∂P = ∫ z, smoothDisk s η z ∂(ν.prod ν) := by
    have heq : ∀ p, H 0 p = (∑ j, c j * (p j).2.1, ∑ j, c j * (p j).2.2) := fun p => by
      simp [H]
    simp_rw [heq]
    have hg_cont : Continuous (fun w : Fin m → ℝ × ℝ =>
        smoothDisk s η (∑ j, c j * (w j).1, ∑ j, c j * (w j).2)) :=
      hcont_sd.comp (Continuous.prodMk
        (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_fst.comp (continuous_apply j)))
        (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_snd.comp (continuous_apply j))))
    rw [mp_integral_comp hmp_snd hg_cont.aestronglyMeasurable]
    have hmp_lin : MeasurePreserving (fun w : Fin m → ℝ × ℝ => (∑ j, c j * (w j).1, ∑ j, c j * (w j).2))
        (Measure.pi fun _ : Fin m => ν.prod ν) (ν.prod ν) :=
      ⟨by fun_prop, linear_comb_gaussian_half c hsum⟩
    exact mp_integral_comp hmp_lin hcont_sd.aestronglyMeasurable
  rw [← hHm, ← hH0]
  have htel : ∫ p, smoothDisk s η (H m p) ∂P - ∫ p, smoothDisk s η (H 0 p) ∂P =
      ∑ k ∈ Finset.range m,
        (∫ p, smoothDisk s η (H (k + 1) p) ∂P - ∫ p, smoothDisk s η (H k p) ∂P) :=
    (Finset.sum_range_sub (fun k => ∫ p, smoothDisk s η (H k p) ∂P) m).symm
  rw [htel]
  calc |∑ k ∈ Finset.range m,
        (∫ p, smoothDisk s η (H (k + 1) p) ∂P - ∫ p, smoothDisk s η (H k p) ∂P)|
      ≤ ∑ k ∈ Finset.range m,
        |∫ p, smoothDisk s η (H (k + 1) p) ∂P - ∫ p, smoothDisk s η (H k p) ∂P| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin m, 4000000 * (1 + s) ^ (3 / 2 : ℝ) / η ^ 3 * (c j) ^ 3 := by
        rw [← Fin.sum_univ_eq_sum_range (fun k =>
          |∫ p, smoothDisk s η (H (k + 1) p) ∂P - ∫ p, smoothDisk s η (H k p) ∂P|) m]
        exact Finset.sum_le_sum fun j _ => lindeberg_smoothDisk_step c hc_nn s η hs hη0 hη1 j.val j.isLt
    _ = 4000000 * (1 + s) ^ (3 / 2 : ℝ) / η ^ 3 * ∑ j : Fin m, (c j) ^ 3 := by
        rw [← Finset.mul_sum]
    _ ≤ 4000000 * (1 + s) ^ (3 / 2 : ℝ) / η ^ 3 * ρ := by
        have hsum3 : ∑ j : Fin m, (c j) ^ 3 ≤ ρ := by
          calc ∑ j : Fin m, (c j) ^ 3
              ≤ ∑ j : Fin m, ρ * (c j) ^ 2 := Finset.sum_le_sum fun j _ => by
                have := hc_nn j; have := hρ j
                calc (c j) ^ 3 = c j * (c j) ^ 2 := by ring
                  _ ≤ ρ * (c j) ^ 2 := mul_le_mul_of_nonneg_right (hρ j) (sq_nonneg _)
            _ = ρ * ∑ j : Fin m, (c j) ^ 2 := by rw [← Finset.mul_sum]
            _ = ρ := by rw [hsum, mul_one]
        gcongr

-- Sub-Gaussian tail and 4th moment for 2D random walk Z(θ) = (∑ c_j cos θ_j, ∑ c_j sin θ_j)
private lemma walk_mgf_cos_le {m : ℕ} (c : Fin m → ℝ) (hsum : ∑ j, (c j) ^ 2 = 1) (t : ℝ) :
    let Pθ := Measure.pi fun _ : Fin m => unif2pi
    ∫ θ, Real.exp (t * ∑ j, c j * Real.cos (θ j)) ∂Pθ ≤ Real.exp (t ^ 2) := by
  intro Pθ
  have hprod : (fun θ : Fin m → ℝ => Real.exp (t * ∑ j, c j * Real.cos (θ j))) =
      fun θ => ∏ j, Real.exp ((t * c j) * Real.cos (θ j)) := by
    ext θ; rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ => by ring_nf
  rw [hprod]
  dsimp only [Pθ]
  rw [integral_fintype_prod_eq_prod (fun j x => Real.exp ((t * c j) * Real.cos x))]
  calc ∏ j : Fin m, ∫ x, Real.exp ((t * c j) * Real.cos x) ∂unif2pi
      ≤ ∏ j : Fin m, Real.exp ((t * c j) ^ 2) :=
        Finset.prod_le_prod (fun j _ => integral_nonneg fun x => (Real.exp_pos _).le)
          (fun j _ => exp_cos_unif2pi_le (t * c j))
    _ = Real.exp (∑ j : Fin m, (t * c j) ^ 2) := (Real.exp_sum _ _).symm
    _ = Real.exp (t ^ 2) := by
        congr 1
        simp_rw [mul_pow, ← Finset.mul_sum, hsum, mul_one]

private lemma walk_mgf_sin_le {m : ℕ} (c : Fin m → ℝ) (hsum : ∑ j, (c j) ^ 2 = 1) (t : ℝ) :
    let Pθ := Measure.pi fun _ : Fin m => unif2pi
    ∫ θ, Real.exp (t * ∑ j, c j * Real.sin (θ j)) ∂Pθ ≤ Real.exp (t ^ 2) := by
  intro Pθ
  have hprod : (fun θ : Fin m → ℝ => Real.exp (t * ∑ j, c j * Real.sin (θ j))) =
      fun θ => ∏ j, Real.exp ((t * c j) * Real.sin (θ j)) := by
    ext θ; rw [Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun j _ => by ring_nf
  rw [hprod]
  dsimp only [Pθ]
  rw [integral_fintype_prod_eq_prod (fun j x => Real.exp ((t * c j) * Real.sin x))]
  calc ∏ j : Fin m, ∫ x, Real.exp ((t * c j) * Real.sin x) ∂unif2pi
      ≤ ∏ j : Fin m, Real.exp ((t * c j) ^ 2) :=
        Finset.prod_le_prod (fun j _ => integral_nonneg fun x => (Real.exp_pos _).le)
          (fun j _ => exp_sin_unif2pi_le (t * c j))
    _ = Real.exp (∑ j : Fin m, (t * c j) ^ 2) := (Real.exp_sum _ _).symm
    _ = Real.exp (t ^ 2) := by
        congr 1
        simp_rw [mul_pow, ← Finset.mul_sum, hsum, mul_one]

private lemma subgaussian_walk_tail {m : ℕ} (c : Fin m → ℝ) (hsum : ∑ j, (c j) ^ 2 = 1)
    {s : ℝ} (hs : 0 ≤ s) :
    let Pθ := Measure.pi fun _ : Fin m => unif2pi
    (Pθ {θ | s < (∑ j, c j * Real.cos (θ j)) ^ 2 + (∑ j, c j * Real.sin (θ j)) ^ 2}).toReal ≤
      4 * Real.exp (-s / 8) := by
  intro Pθ
  let Z1 : (Fin m → ℝ) → ℝ := fun θ => ∑ j, c j * Real.cos (θ j)
  let Z2 : (Fin m → ℝ) → ℝ := fun θ => ∑ j, c j * Real.sin (θ j)
  have htail_one : ∀ (X : (Fin m → ℝ) → ℝ) (hXm : Measurable X) (M : ℝ) (hXb : ∀ θ, |X θ| ≤ M)
      (hmgf : ∀ t : ℝ, ∫ θ, Real.exp (t * X θ) ∂Pθ ≤ Real.exp (t ^ 2)) (u : ℝ) (hu : 0 ≤ u),
      (Pθ {θ | u ≤ X θ}).toReal ≤ Real.exp (-u ^ 2 / 4) := by
    intro X hXm M hXb hmgf u hu
    let t := u / 2
    have hpos : 0 < Real.exp (t * u) := Real.exp_pos _
    have hint : Integrable (fun θ => Real.exp (t * X θ)) Pθ :=
      Integrable.of_bound (by fun_prop) (Real.exp (|t| * M)) (ae_of_all _ fun θ => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hXb θ) (abs_nonneg _))))
    have hsub : {θ | u ≤ X θ} ⊆ {θ | Real.exp (t * u) ≤ Real.exp (t * X θ)} := fun θ hθ =>
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hθ (by positivity))
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun θ => (Real.exp_pos (t * X θ)).le)
      hint (Real.exp (t * u))
    have hle : Real.exp (t * u) * (Pθ {θ | u ≤ X θ}).toReal ≤ Real.exp (t ^ 2) := by
      calc Real.exp (t * u) * (Pθ {θ | u ≤ X θ}).toReal
          ≤ Real.exp (t * u) * (Pθ {θ | Real.exp (t * u) ≤ Real.exp (t * X θ)}).toReal :=
            mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (measure_ne_top Pθ _) (measure_mono hsub)) hpos.le
        _ ≤ ∫ θ, Real.exp (t * X θ) ∂Pθ := hmarkov
        _ ≤ Real.exp (t ^ 2) := hmgf t
    calc (Pθ {θ | u ≤ X θ}).toReal
        ≤ Real.exp (t ^ 2) / Real.exp (t * u) := (le_div_iff₀' hpos).mpr hle
      _ = Real.exp (t ^ 2 - t * u) := (Real.exp_sub _ _).symm
      _ = Real.exp (-u ^ 2 / 4) := by congr 1; dsimp [t]; ring
  let M := ∑ j : Fin m, |c j|
  have hZ1_bdd : ∀ θ, |Z1 θ| ≤ M := fun θ => by
    calc |∑ j, c j * Real.cos (θ j)| ≤ ∑ j, |c j * Real.cos (θ j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |c j| := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hZ2_bdd : ∀ θ, |Z2 θ| ≤ M := fun θ => by
    calc |∑ j, c j * Real.sin (θ j)| ≤ ∑ j, |c j * Real.sin (θ j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |c j| := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  let u := Real.sqrt (s / 2)
  have hu_nn : 0 ≤ u := Real.sqrt_nonneg _
  have hu_sq : u ^ 2 = s / 2 := Real.sq_sqrt (by linarith)
  have hsub : {θ | s < Z1 θ ^ 2 + Z2 θ ^ 2} ⊆
      ({θ | u ≤ Z1 θ} ∪ {θ | u ≤ -Z1 θ}) ∪ ({θ | u ≤ Z2 θ} ∪ {θ | u ≤ -Z2 θ}) := by
    intro θ (hθ : s < Z1 θ ^ 2 + Z2 θ ^ 2)
    by_contra hno
    simp only [mem_union, mem_ofPred_eq, not_or, not_le] at hno
    have h1 : Z1 θ ^ 2 ≤ u ^ 2 := by
      have : |Z1 θ| ≤ u := abs_le.mpr ⟨by linarith [hno.1.2], hno.1.1.le⟩
      nlinarith [sq_abs (Z1 θ)]
    have h2 : Z2 θ ^ 2 ≤ u ^ 2 := by
      have : |Z2 θ| ≤ u := abs_le.mpr ⟨by linarith [hno.2.2], hno.2.1.le⟩
      nlinarith [sq_abs (Z2 θ)]
    linarith [hθ, hu_sq]
  have h1 := htail_one Z1 (by fun_prop) M hZ1_bdd (walk_mgf_cos_le c hsum) u hu_nn
  have h2 := htail_one (fun θ => -Z1 θ) (by fun_prop) M (fun θ => by simpa using hZ1_bdd θ)
    (fun t => by simpa [mul_neg, neg_mul, neg_sq] using walk_mgf_cos_le c hsum (-t)) u hu_nn
  have h3 := htail_one Z2 (by fun_prop) M hZ2_bdd (walk_mgf_sin_le c hsum) u hu_nn
  have h4 := htail_one (fun θ => -Z2 θ) (by fun_prop) M (fun θ => by simpa using hZ2_bdd θ)
    (fun t => by simpa [mul_neg, neg_mul, neg_sq] using walk_mgf_sin_le c hsum (-t)) u hu_nn
  have hmu : Pθ {θ | s < Z1 θ ^ 2 + Z2 θ ^ 2} ≤
      (Pθ {θ | u ≤ Z1 θ} + Pθ {θ | u ≤ -Z1 θ}) + (Pθ {θ | u ≤ Z2 θ} + Pθ {θ | u ≤ -Z2 θ}) :=
    (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) (measure_union_le _ _)))
  have htoR := ENNReal.toReal_mono (by finiteness) hmu
  rw [ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)] at htoR
  have hexp_eq : -u ^ 2 / 4 = -s / 8 := by rw [hu_sq]; ring
  rw [hexp_eq] at h1 h2 h3 h4
  linarith

private lemma walk_fourth_moment_le {m : ℕ} (c : Fin m → ℝ) (hsum : ∑ j, (c j) ^ 2 = 1) :
    let Pθ := Measure.pi fun _ : Fin m => unif2pi
    ∫ θ, ((∑ j, c j * Real.cos (θ j)) ^ 2 + (∑ j, c j * Real.sin (θ j)) ^ 2) ^ 2 ∂Pθ ≤ 600 := by
  intro Pθ
  let Z1 : (Fin m → ℝ) → ℝ := fun θ => ∑ j, c j * Real.cos (θ j)
  let Z2 : (Fin m → ℝ) → ℝ := fun θ => ∑ j, c j * Real.sin (θ j)
  have h4_le : ∀ x : ℝ, x ^ 4 ≤ 24 * (Real.exp x + Real.exp (-x)) := fun x => by
    have hpos : ∀ y : ℝ, 0 ≤ y → y ^ 4 ≤ 24 * Real.exp y := fun y hy => by
      have := Real.sum_le_exp_of_nonneg hy 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
      norm_num at this
      have h1 : 0 ≤ y ^ 2 := by positivity
      have h2 : 0 ≤ y ^ 3 := by positivity
      linarith
    rcases le_total 0 x with hx | hx
    · linarith [hpos x hx, Real.exp_pos (-x)]
    · have := hpos (-x) (neg_nonneg.mpr hx)
      have hsq : (-x) ^ 4 = x ^ 4 := by ring
      rw [hsq] at this
      linarith [Real.exp_pos x]
  let M := ∑ j : Fin m, |c j|
  have hZ1_bdd : ∀ θ, |Z1 θ| ≤ M := fun θ => by
    calc |∑ j, c j * Real.cos (θ j)| ≤ ∑ j, |c j * Real.cos (θ j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |c j| := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
  have hZ2_bdd : ∀ θ, |Z2 θ| ≤ M := fun θ => by
    calc |∑ j, c j * Real.sin (θ j)| ≤ ∑ j, |c j * Real.sin (θ j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, |c j| := Finset.sum_le_sum fun j _ => by
          rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
  have hint_exp : ∀ (X : (Fin m → ℝ) → ℝ), Measurable X → (∀ θ, |X θ| ≤ M) →
      Integrable (fun θ => Real.exp (X θ)) Pθ := fun X hXm hXb =>
    Integrable.of_bound (by fun_prop) (Real.exp M) (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (hXb θ)))
  have he1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have habs4 : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x => by
    calc |x| ^ 4 = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [sq_abs]
      _ = x ^ 4 := by ring
  have hiZ1 : Integrable (fun θ => Z1 θ ^ 4) Pθ :=
    Integrable.of_bound (by fun_prop) (M ^ 4) (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← habs4]
      exact pow_le_pow_left₀ (abs_nonneg _) (hZ1_bdd θ) 4)
  have hiZ2 : Integrable (fun θ => Z2 θ ^ 4) Pθ :=
    Integrable.of_bound (by fun_prop) (M ^ 4) (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← habs4]
      exact pow_le_pow_left₀ (abs_nonneg _) (hZ2_bdd θ) 4)
  have hZ1_4 : ∫ θ, Z1 θ ^ 4 ∂Pθ ≤ 150 := by
    have hi1 := hint_exp Z1 (by fun_prop) hZ1_bdd
    have hi2 := hint_exp (fun θ => -Z1 θ) (by fun_prop) (fun θ => by simpa using hZ1_bdd θ)
    calc ∫ θ, Z1 θ ^ 4 ∂Pθ
        ≤ ∫ θ, 24 * (Real.exp (Z1 θ) + Real.exp (-Z1 θ)) ∂Pθ :=
          integral_mono hiZ1 ((hi1.add hi2).const_mul 24) (fun θ => h4_le (Z1 θ))
      _ = 24 * (∫ θ, Real.exp (Z1 θ) ∂Pθ + ∫ θ, Real.exp (-Z1 θ) ∂Pθ) := by
          rw [integral_const_mul, integral_add hi1 hi2]
      _ ≤ 24 * (Real.exp 1 + Real.exp 1) := by
          have ha := walk_mgf_cos_le c hsum 1
          have hb := walk_mgf_cos_le c hsum (-1)
          simp only [one_mul, one_pow, neg_one_mul, neg_sq] at ha hb
          linarith
      _ ≤ 150 := by linarith
  have hZ2_4 : ∫ θ, Z2 θ ^ 4 ∂Pθ ≤ 150 := by
    have hi1 := hint_exp Z2 (by fun_prop) hZ2_bdd
    have hi2 := hint_exp (fun θ => -Z2 θ) (by fun_prop) (fun θ => by simpa using hZ2_bdd θ)
    calc ∫ θ, Z2 θ ^ 4 ∂Pθ
        ≤ ∫ θ, 24 * (Real.exp (Z2 θ) + Real.exp (-Z2 θ)) ∂Pθ :=
          integral_mono hiZ2 ((hi1.add hi2).const_mul 24) (fun θ => h4_le (Z2 θ))
      _ = 24 * (∫ θ, Real.exp (Z2 θ) ∂Pθ + ∫ θ, Real.exp (-Z2 θ) ∂Pθ) := by
          rw [integral_const_mul, integral_add hi1 hi2]
      _ ≤ 24 * (Real.exp 1 + Real.exp 1) := by
          have ha := walk_mgf_sin_le c hsum 1
          have hb := walk_mgf_sin_le c hsum (-1)
          simp only [one_mul, one_pow, neg_one_mul, neg_sq] at ha hb
          linarith
      _ ≤ 150 := by linarith
  have hi_tot : Integrable (fun θ => (Z1 θ ^ 2 + Z2 θ ^ 2) ^ 2) Pθ :=
    Integrable.of_bound (by fun_prop) ((2 * M ^ 2) ^ 2) (ae_of_all _ fun θ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      have h1 : Z1 θ ^ 2 ≤ M ^ 2 := by rw [← sq_abs (Z1 θ)]; exact pow_le_pow_left₀ (abs_nonneg _) (hZ1_bdd θ) 2
      have h2 : Z2 θ ^ 2 ≤ M ^ 2 := by rw [← sq_abs (Z2 θ)]; exact pow_le_pow_left₀ (abs_nonneg _) (hZ2_bdd θ) 2
      exact pow_le_pow_left₀ (by positivity) (by linarith) 2)
  calc ∫ θ, (Z1 θ ^ 2 + Z2 θ ^ 2) ^ 2 ∂Pθ
      ≤ ∫ θ, (2 * Z1 θ ^ 4 + 2 * Z2 θ ^ 4) ∂Pθ :=
        integral_mono hi_tot ((hiZ1.const_mul 2).add (hiZ2.const_mul 2)) fun θ => by
          dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (Z1 θ ^ 2 - Z2 θ ^ 2)]
    _ = 2 * ∫ θ, Z1 θ ^ 4 ∂Pθ + 2 * ∫ θ, Z2 θ ^ 4 ∂Pθ := by
        rw [integral_add (hiZ1.const_mul 2) (hiZ2.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ 600 := by linarith

-- Gaussian 2D disk probability = 1 - exp(-s) from Box-Muller
private lemma gaussian_disk_prob {s : ℝ} (hs : 0 ≤ s) :
    let ν := gaussianReal 0 (1 / 2 : ℝ≥0)
    ((ν.prod ν) {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ s}).toReal = 1 - Real.exp (-s) := by
  intro ν
  have hmeas_disk : MeasurableSet {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ s} :=
    measurableSet_le (by fun_prop) measurable_const
  dsimp only [ν]
  rw [← box_muller_law, Measure.map_apply measurable_boxMuller hmeas_disk]
  have hpre : ((fun p : ℝ × ℝ => boxMuller p.1 p.2) ⁻¹' {z | z.1 ^ 2 + z.2 ^ 2 ≤ s}) ∩
      (Ioo (0 : ℝ) 1 ×ˢ univ) = Ioo 0 (1 - Real.exp (-s)) ×ˢ univ ∪
      ({1 - Real.exp (-s)} ∩ Ioo (0 : ℝ) 1) ×ˢ univ := by
    ext ⟨v, α⟩
    simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq, mem_prod, mem_Ioo, mem_univ, and_true,
      mem_union, mem_singleton_iff, boxMuller]
    constructor
    · rintro ⟨hle, hv0, hv1⟩
      have hsq : (Real.sqrt (-Real.log (1 - v)) * Real.cos α) ^ 2 +
          (Real.sqrt (-Real.log (1 - v)) * Real.sin α) ^ 2 = -Real.log (1 - v) := by
        have hnn : 0 ≤ -Real.log (1 - v) := neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
        calc _ = (Real.sqrt (-Real.log (1 - v))) ^ 2 * ((Real.cos α) ^ 2 + (Real.sin α) ^ 2) := by ring
          _ = -Real.log (1 - v) := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.sq_sqrt hnn]
      rw [hsq] at hle
      have hlog : -s ≤ Real.log (1 - v) := by linarith
      have hexp : Real.exp (-s) ≤ 1 - v := by
        have := Real.exp_le_exp.mpr hlog
        rwa [Real.exp_log (by linarith)] at this
      have hvle : v ≤ 1 - Real.exp (-s) := by linarith
      rcases lt_or_eq_of_le hvle with hlt | heq
      · exact Or.inl ⟨hv0, hlt⟩
      · exact Or.inr ⟨heq, hv0, hv1⟩
    · intro h
      have h1 : 0 < v ∧ v < 1 ∧ v ≤ 1 - Real.exp (-s) := by
        rcases h with ⟨hv0, hvlt⟩ | ⟨heq, hv0, hv1⟩
        · exact ⟨hv0, lt_of_lt_of_le hvlt (by linarith [Real.exp_pos (-s)]), hvlt.le⟩
        · exact ⟨hv0, hv1, heq.le⟩
      refine ⟨?_, h1.1, h1.2.1⟩
      have hnn : 0 ≤ -Real.log (1 - v) := neg_nonneg.mpr (Real.log_nonpos (by linarith) (by linarith))
      have hsq : (Real.sqrt (-Real.log (1 - v)) * Real.cos α) ^ 2 +
          (Real.sqrt (-Real.log (1 - v)) * Real.sin α) ^ 2 = -Real.log (1 - v) := by
        calc _ = (Real.sqrt (-Real.log (1 - v))) ^ 2 * ((Real.cos α) ^ 2 + (Real.sin α) ^ 2) := by ring
          _ = -Real.log (1 - v) := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.sq_sqrt hnn]
      rw [hsq]
      have hexp : Real.exp (-s) ≤ 1 - v := by linarith [h1.2.2]
      have hlog : -s ≤ Real.log (1 - v) := by
        have := Real.log_le_log (Real.exp_pos _) hexp
        rwa [Real.log_exp] at this
      linarith
  have hm_eq : (unif01.prod unif2pi) ((fun p : ℝ × ℝ => boxMuller p.1 p.2) ⁻¹' {z | z.1 ^ 2 + z.2 ^ 2 ≤ s}) =
      unif01 (Iic (1 - Real.exp (-s))) := by
    have hae : (unif01.prod unif2pi) (Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ))ᶜ = 0 := by
      rw [prob_compl_eq_zero_iff (measurableSet_Ioo.prod MeasurableSet.univ)]
      rw [Measure.prod_prod, measure_univ, mul_one, unif01_eq_restrict_Ioo,
        Measure.restrict_apply measurableSet_Ioo, inter_self, Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
    have h1 : (unif01.prod unif2pi) ((fun p : ℝ × ℝ => boxMuller p.1 p.2) ⁻¹' {z | z.1 ^ 2 + z.2 ^ 2 ≤ s}) =
        (unif01.prod unif2pi) (((fun p : ℝ × ℝ => boxMuller p.1 p.2) ⁻¹' {z | z.1 ^ 2 + z.2 ^ 2 ≤ s}) ∩
          (Ioo (0 : ℝ) 1 ×ˢ univ)) :=
      (measure_inter_ae_right hae).symm
    rw [h1, hpre]
    have hsing : (unif01.prod unif2pi) (({1 - Real.exp (-s)} ∩ Ioo (0 : ℝ) 1) ×ˢ (univ : Set ℝ)) = 0 := by
      rw [Measure.prod_prod, measure_univ, mul_one]
      exact measure_mono_null inter_subset_left (by
        rw [unif01_eq_restrict, Measure.restrict_apply (measurableSet_singleton _)]
        exact measure_mono_null inter_subset_left (Real.volume_singleton))
    rw [measure_union_null_r hsing, Measure.prod_prod, measure_univ, mul_one,
      unif01_eq_restrict_Ioo, Measure.restrict_apply measurableSet_Ioo,
      Measure.restrict_apply measurableSet_Iic]
    have hle1 : 1 - Real.exp (-s) < 1 := by linarith [Real.exp_pos (-s)]
    have hIic : Iic (1 - Real.exp (-s)) ∩ Ioo (0 : ℝ) 1 = Ioc (0 : ℝ) (1 - Real.exp (-s)) := by
      ext x; simp only [mem_inter_iff, mem_Iic, mem_Ioo, mem_Ioc]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1, lt_of_le_of_lt h2 hle1⟩⟩
    rw [Ioo_inter_Ioo, max_self, min_eq_left hle1.le, hIic, Real.volume_Ioo, Real.volume_Ioc]
  rw [hm_eq, unif01_Iic]
  have hle1 : 1 - Real.exp (-s) ≤ 1 := by linarith [Real.exp_pos (-s)]
  have hge0 : 0 ≤ 1 - Real.exp (-s) := by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)]
  rw [min_eq_right hle1, max_eq_right hge0, ENNReal.toReal_ofReal hge0]

-- Uniform CDF comparison for R(θ) = √(Z1^2 + Z2^2) against Rayleigh 1 - exp(-t^2)
private lemma radial_cdf_diff {m : ℕ} (c : Fin m → ℝ) (hc_nn : ∀ j, 0 ≤ c j)
    (hsum : ∑ j, (c j) ^ 2 = 1) {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ : ∀ j, c j ≤ ρ) (t : ℝ) (ht : 0 ≤ t) :
    let Pθ := Measure.pi fun _ : Fin m => unif2pi
    let R : (Fin m → ℝ) → ℝ := fun θ =>
      Real.sqrt ((∑ j, c j * Real.cos (θ j)) ^ 2 + (∑ j, c j * Real.sin (θ j)) ^ 2)
    |cdfAt Pθ R t - (1 - Real.exp (-t ^ 2))| ≤ (10 ^ 8 : ℝ) * ρ ^ (1 / 5 : ℝ) := by
  intro Pθ R
  let ν := gaussianReal 0 (1 / 2 : ℝ≥0)
  let Z : (Fin m → ℝ) → ℝ × ℝ := fun θ => (∑ j, c j * Real.cos (θ j), ∑ j, c j * Real.sin (θ j))
  have hR_le_iff : ∀ θ, R θ ≤ t ↔ (Z θ).1 ^ 2 + (Z θ).2 ^ 2 ≤ t ^ 2 := fun θ => by
    dsimp [R, Z]; exact Real.sqrt_le_left ht
  let s := t ^ 2
  have hs : 0 ≤ s := sq_nonneg t
  by_cases hρ_big : (1 / 100 : ℝ) ≤ ρ
  · have hb := cdfAt_bounds Pθ R t
    have he0 : 0 ≤ 1 - Real.exp (-s) := by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)]
    have he1 : 1 - Real.exp (-s) ≤ 1 := by linarith [Real.exp_pos (-s)]
    have hdiff1 : |cdfAt Pθ R t - (1 - Real.exp (-s))| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hr5 : (1 / 100 : ℝ) ^ (1 / 5 : ℝ) ≤ ρ ^ (1 / 5 : ℝ) :=
      Real.rpow_le_rpow (by norm_num) hρ_big (by norm_num)
    have hpow : (1 : ℝ) ≤ (10 ^ 8 : ℝ) * (1 / 100 : ℝ) ^ (1 / 5 : ℝ) := by
      have h100 : (1 / 100 : ℝ) ≤ (1 / 100 : ℝ) ^ (1 / 5 : ℝ) := by
        calc (1 / 100 : ℝ) = (1 / 100 : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (1 / 100 : ℝ) ^ (1 / 5 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by norm_num)
      linarith
    linarith
  · push Not at hρ_big
    by_cases hs_big : ρ ^ (-(1 / 8 : ℝ)) ≤ s
    · have hcompl : 1 - cdfAt Pθ R t = (Pθ {θ | s < (Z θ).1 ^ 2 + (Z θ).2 ^ 2}).toReal := by
        have hmeas : MeasurableSet {θ | R θ ≤ t} := measurableSet_le (by fun_prop) measurable_const
        have hset : {θ | R θ ≤ t}ᶜ = {θ | s < (Z θ).1 ^ 2 + (Z θ).2 ^ 2} := by
          ext θ; simp only [mem_compl_iff, mem_ofPred_eq, hR_le_iff, not_le, s]
        have hm := measure_compl hmeas (measure_ne_top Pθ _)
        rw [measure_univ, hset] at hm
        have := congrArg ENNReal.toReal hm
        rw [ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at this
        exact this.symm
      have htail1 : 1 - cdfAt Pθ R t ≤ 4 * Real.exp (-s / 8) := by
        rw [hcompl]; exact subgaussian_walk_tail c hsum hs
      have htail1_nn : 0 ≤ 1 - cdfAt Pθ R t := by linarith [(cdfAt_bounds Pθ R t).2]
      have htail2 : Real.exp (-s) ≤ Real.exp (-s / 8) := Real.exp_le_exp.mpr (by linarith)
      have hexp_inv : Real.exp (-s / 8) ≤ 128 / s ^ 2 := by
        have hge : (s / 8) ^ 2 / 2 ≤ Real.exp (s / 8) := by
          have := Real.sum_le_exp_of_nonneg (show 0 ≤ s / 8 by linarith) 3
          simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
          norm_num at this; linarith
        have hs_pos : 0 < s := lt_of_lt_of_le (Real.rpow_pos_of_pos hρ_pos _) hs_big
        rw [show -s / 8 = -(s / 8) by ring, Real.exp_neg, le_div_iff₀ (pow_pos hs_pos 2),
          inv_mul_le_iff₀ (Real.exp_pos (s / 8))]
        linarith
      have hs_sq_ge : ρ ^ (-(1 / 4 : ℝ)) ≤ s ^ 2 := by
        have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hρ_pos.le _) hs_big 2
        rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le] at h1
        have heq_exp : -(1 / 4 : ℝ) = -(1 / 8 : ℝ) * ((2 : ℕ) : ℝ) := by norm_num
        rw [heq_exp]; exact h1
      have h128 : 128 / s ^ 2 ≤ 128 * ρ ^ (1 / 5 : ℝ) := by
        have hpos1 : 0 < ρ ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hρ_pos _
        have hdiv : 128 / s ^ 2 ≤ 128 / ρ ^ (-(1 / 4 : ℝ)) :=
          div_le_div_of_nonneg_left (by norm_num) hpos1 hs_sq_ge
        have hinv : 128 / ρ ^ (-(1 / 4 : ℝ)) = 128 * ρ ^ (1 / 4 : ℝ) := by
          rw [Real.rpow_neg hρ_pos.le, div_inv_eq_mul]
        have hmon : ρ ^ (1 / 4 : ℝ) ≤ ρ ^ (1 / 5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hρ_pos (by linarith) (by norm_num)
        linarith
      change |cdfAt Pθ R t - (1 - Real.exp (-s))| ≤ (10 ^ 8 : ℝ) * ρ ^ (1 / 5 : ℝ)
      have hdiff_eq : cdfAt Pθ R t - (1 - Real.exp (-s)) = Real.exp (-s) - (1 - cdfAt Pθ R t) := by ring
      rw [hdiff_eq, abs_le]
      constructor
      · linarith [Real.exp_pos (-s)]
      · linarith
    · push Not at hs_big
      let η := ρ ^ (1 / 5 : ℝ)
      have hη0 : 0 < η := Real.rpow_pos_of_pos hρ_pos _
      have hη1 : η ≤ 1 := Real.rpow_le_one hρ_pos.le (by linarith) (by norm_num)
      have h1s_le : 1 + s ≤ 2 * ρ ^ (-(1 / 8 : ℝ)) := by
        have hge1 : (1 : ℝ) ≤ ρ ^ (-(1 / 8 : ℝ)) := by
          rw [Real.rpow_neg hρ_pos.le]
          exact one_le_inv₀ (Real.rpow_pos_of_pos hρ_pos _) |>.mpr
            (Real.rpow_le_one hρ_pos.le (by linarith) (by norm_num))
        linarith
      have hlin_err : ∀ s' : ℝ, 0 ≤ s' → s' ≤ s →
          4000000 * (1 + s') ^ (3 / 2 : ℝ) / η ^ 3 * ρ ≤ 12000000 * ρ ^ (1 / 5 : ℝ) := by
        intro s' hs' hle
        have h1 : (1 + s') ^ (3 / 2 : ℝ) ≤ (2 * ρ ^ (-(1 / 8 : ℝ))) ^ (3 / 2 : ℝ) :=
          Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
        have h2 : (2 * ρ ^ (-(1 / 8 : ℝ))) ^ (3 / 2 : ℝ) =
            (2 : ℝ) ^ (3 / 2 : ℝ) * ρ ^ (-(3 / 16 : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg hρ_pos.le _),
            ← Real.rpow_mul hρ_pos.le]
          congr 2; norm_num
        have h2_le : (2 : ℝ) ^ (3 / 2 : ℝ) ≤ 3 := by
          have : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = 8 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          have hsq : ((2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 ≤ 3 ^ 2 := by linarith
          exact le_of_sq_le_sq hsq (by norm_num)
        have hη3 : η ^ 3 = ρ ^ (3 / 5 : ℝ) := by
          dsimp [η]; rw [← Real.rpow_natCast, ← Real.rpow_mul hρ_pos.le]; norm_num
        have hpow_comb : ρ ^ (-(3 / 16 : ℝ)) / ρ ^ (3 / 5 : ℝ) * ρ = ρ ^ (17 / 80 : ℝ) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg hρ_pos.le, ← Real.rpow_add hρ_pos]
          conv_lhs => rhs; rw [← Real.rpow_one ρ]
          rw [← Real.rpow_add hρ_pos]; congr 1; norm_num
        have hpow_le : ρ ^ (17 / 80 : ℝ) ≤ ρ ^ (1 / 5 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hρ_pos (by linarith) (by norm_num)
        calc 4000000 * (1 + s') ^ (3 / 2 : ℝ) / η ^ 3 * ρ
            ≤ 4000000 * (3 * ρ ^ (-(3 / 16 : ℝ))) / ρ ^ (3 / 5 : ℝ) * ρ := by
              rw [hη3]
              have hle3 : (1 + s') ^ (3 / 2 : ℝ) ≤ 3 * ρ ^ (-(3 / 16 : ℝ)) := by
                calc _ ≤ (2 : ℝ) ^ (3 / 2 : ℝ) * ρ ^ (-(3 / 16 : ℝ)) := h2 ▸ h1
                  _ ≤ 3 * ρ ^ (-(3 / 16 : ℝ)) :=
                    mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hρ_pos.le _)
              gcongr
          _ = 12000000 * (ρ ^ (-(3 / 16 : ℝ)) / ρ ^ (3 / 5 : ℝ) * ρ) := by ring
          _ = 12000000 * ρ ^ (17 / 80 : ℝ) := by rw [hpow_comb]
          _ ≤ 12000000 * ρ ^ (1 / 5 : ℝ) := by gcongr
      -- Sandwich inequalities for smoothDisk
      have hind_le_sd : ∀ (s' : ℝ) (z : ℝ × ℝ),
          ({w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ s'}).indicator (fun _ => (1 : ℝ)) z ≤
            smoothDisk s' η z := fun s' z => by
        by_cases hz : z.1 ^ 2 + z.2 ^ 2 ≤ s'
        · rw [Set.indicator_of_mem (show z ∈ {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ s'} from hz)]
          unfold smoothDisk bump
          rw [if_pos (div_nonpos_of_nonpos_of_nonneg (by linarith) hη0.le)]
        · rw [Set.indicator_of_notMem (show z ∉ {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ s'} from hz)]
          exact (bump_bounds _).1
      have hsd_le_ind : ∀ (s' : ℝ) (z : ℝ × ℝ),
          smoothDisk s' η z ≤
            ({w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ s' + η}).indicator (fun _ => (1 : ℝ)) z := fun s' z => by
        by_cases hz : z.1 ^ 2 + z.2 ^ 2 ≤ s' + η
        · rw [Set.indicator_of_mem (show z ∈ {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ s' + η} from hz)]
          exact (bump_bounds _).2.1
        · rw [Set.indicator_of_notMem (show z ∉ {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ s' + η} from hz)]
          push Not at hz
          unfold smoothDisk bump
          have hge1 : 1 ≤ (z.1 ^ 2 + z.2 ^ 2 - s') / η := (one_le_div hη0).mpr (by linarith)
          rw [if_neg (by linarith), if_pos hge1]
      have hsd_int_P : ∀ s' : ℝ, Integrable (fun θ => smoothDisk s' η (Z θ)) Pθ := fun s' =>
        Integrable.of_bound
          ((continuous_iff_continuousAt.mpr fun x => (hasDerivAt_bump x).continuousAt).measurable.comp
            (by fun_prop)).aestronglyMeasurable 1 (ae_of_all _ fun θ => by
          unfold smoothDisk
          rw [Real.norm_eq_abs, abs_of_nonneg (bump_bounds _).1]; exact (bump_bounds _).2.1)
      have hsd_int_G : ∀ s' : ℝ, Integrable (fun z => smoothDisk s' η z) (ν.prod ν) := fun s' =>
        Integrable.of_bound
          ((continuous_iff_continuousAt.mpr fun x => (hasDerivAt_bump x).continuousAt).measurable.comp
            (by fun_prop)).aestronglyMeasurable 1 (ae_of_all _ fun z => by
          unfold smoothDisk
          rw [Real.norm_eq_abs, abs_of_nonneg (bump_bounds _).1]; exact (bump_bounds _).2.1)
      have hind_int_P : ∀ s' : ℝ, Integrable (fun θ =>
          ({w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ s'}).indicator (fun _ => (1 : ℝ)) (Z θ)) Pθ := fun s' => by
        have hm : MeasurableSet {θ | (Z θ).1 ^ 2 + (Z θ).2 ^ 2 ≤ s'} :=
          measurableSet_le (by fun_prop) measurable_const
        have heq : (fun θ => ({w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ s'}).indicator (fun _ => (1 : ℝ)) (Z θ)) =
            ({θ | (Z θ).1 ^ 2 + (Z θ).2 ^ 2 ≤ s'}).indicator (fun _ => (1 : ℝ)) := by
          ext θ; by_cases h : (Z θ).1 ^ 2 + (Z θ).2 ^ 2 ≤ s' <;> simp [h]
        rw [heq]; exact (integrable_const (1 : ℝ)).indicator hm
      have hind_int_G : ∀ s' : ℝ, Integrable (fun z =>
          ({w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ s'}).indicator (fun _ => (1 : ℝ)) z) (ν.prod ν) := fun s' =>
        (integrable_const (1 : ℝ)).indicator (measurableSet_le (by fun_prop) measurable_const)
      -- Upper bound: cdfAt Pθ R t ≤ (1 - exp(-s)) + η + 12000000 * ρ^(1/5)
      have hupper : cdfAt Pθ R t ≤ (1 - Real.exp (-s)) + 12000001 * ρ ^ (1 / 5 : ℝ) := by
        have h1 : cdfAt Pθ R t ≤ ∫ θ, smoothDisk s η (Z θ) ∂Pθ := by
          have hset : {θ | R θ ≤ t} = {θ | (Z θ).1 ^ 2 + (Z θ).2 ^ 2 ≤ s} := by
            ext θ; exact hR_le_iff θ
          have hmeas : MeasurableSet {θ | (Z θ).1 ^ 2 + (Z θ).2 ^ 2 ≤ s} :=
            measurableSet_le (by fun_prop) measurable_const
          have heq_ind : cdfAt Pθ R t =
              ∫ θ, ({w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ s}).indicator (fun _ => (1 : ℝ)) (Z θ) ∂Pθ := by
            have hfn : (fun θ => ({w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ s}).indicator (fun _ => (1 : ℝ)) (Z θ)) =
                ({θ | (Z θ).1 ^ 2 + (Z θ).2 ^ 2 ≤ s}).indicator (fun _ => (1 : ℝ)) := by
              ext θ; by_cases h : (Z θ).1 ^ 2 + (Z θ).2 ^ 2 ≤ s <;> simp [h]
            rw [hfn, integral_indicator_const _ hmeas, smul_eq_mul, mul_one, Measure.real_def, cdfAt, hset]
          rw [heq_ind]
          exact integral_mono (hind_int_P s) (hsd_int_P s) (fun θ => hind_le_sd s (Z θ))
        have h2 := lindeberg_smoothDisk c hc_nn hsum hρ s η hs hη0 hη1
        have h3 : ∫ z, smoothDisk s η z ∂(ν.prod ν) ≤ 1 - Real.exp (-(s + η)) := by
          have hmeas : MeasurableSet {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ s + η} :=
            measurableSet_le (by fun_prop) measurable_const
          calc ∫ z, smoothDisk s η z ∂(ν.prod ν)
              ≤ ∫ z, ({w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ s + η}).indicator (fun _ => (1 : ℝ)) z ∂(ν.prod ν) :=
                integral_mono (hsd_int_G s) (hind_int_G (s + η)) (fun z => hsd_le_ind s z)
            _ = ((ν.prod ν) {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ s + η}).toReal := by
                rw [integral_indicator_const _ hmeas, smul_eq_mul, mul_one, Measure.real_def]
            _ = 1 - Real.exp (-(s + η)) := gaussian_disk_prob (by linarith)
        have h4 : (1 - Real.exp (-(s + η))) - (1 - Real.exp (-s)) ≤ η := by
          have hfactor : (1 - Real.exp (-(s + η))) - (1 - Real.exp (-s)) =
              Real.exp (-s) * (1 - Real.exp (-η)) := by
            rw [show -(s + η) = -s + (-η) by ring, Real.exp_add]; ring
          rw [hfactor]
          have h1e : 1 - Real.exp (-η) ≤ η := by linarith [Real.add_one_le_exp (-η)]
          have hes : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          have h1e_nn : 0 ≤ 1 - Real.exp (-η) := by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hη0.le)]
          nlinarith [Real.exp_pos (-s)]
        have h5 := hlin_err s hs le_rfl
        have h2' := (abs_le.mp h2).2
        dsimp [Z, Pθ, ν] at h1 h2' h3
        linarith
      -- Lower bound: (1 - exp(-s)) - 12000001 * ρ^(1/5) ≤ cdfAt Pθ R t
      have hlower : (1 - Real.exp (-s)) - 12000001 * ρ ^ (1 / 5 : ℝ) ≤ cdfAt Pθ R t := by
        by_cases hsη : s ≤ η
        · have h1e : 1 - Real.exp (-s) ≤ s := by linarith [Real.add_one_le_exp (-s)]
          linarith [(cdfAt_bounds Pθ R t).1]
        · push Not at hsη
          let s' := s - η
          have hs' : 0 ≤ s' := by linarith
          have h1 : ∫ θ, smoothDisk s' η (Z θ) ∂Pθ ≤ cdfAt Pθ R t := by
            have hset : {θ | R θ ≤ t} = {θ | (Z θ).1 ^ 2 + (Z θ).2 ^ 2 ≤ s' + η} := by
              ext θ; simp only [mem_ofPred_eq, hR_le_iff]; dsimp [s, s']; ring_nf
            have hmeas : MeasurableSet {θ | (Z θ).1 ^ 2 + (Z θ).2 ^ 2 ≤ s' + η} :=
              measurableSet_le (by fun_prop) measurable_const
            have heq_ind : cdfAt Pθ R t =
                ∫ θ, ({w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ s' + η}).indicator (fun _ => (1 : ℝ)) (Z θ) ∂Pθ := by
              have hfn : (fun θ => ({w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ s' + η}).indicator (fun _ => (1 : ℝ)) (Z θ)) =
                  ({θ | (Z θ).1 ^ 2 + (Z θ).2 ^ 2 ≤ s' + η}).indicator (fun _ => (1 : ℝ)) := by
                ext θ; by_cases h : (Z θ).1 ^ 2 + (Z θ).2 ^ 2 ≤ s' + η <;> simp [h]
              rw [hfn, integral_indicator_const _ hmeas, smul_eq_mul, mul_one, Measure.real_def, cdfAt, hset]
            rw [heq_ind]
            exact integral_mono (hsd_int_P s') (hind_int_P (s' + η)) (fun θ => hsd_le_ind s' (Z θ))
          have h2 := lindeberg_smoothDisk c hc_nn hsum hρ s' η hs' hη0 hη1
          have h3 : 1 - Real.exp (-s') ≤ ∫ z, smoothDisk s' η z ∂(ν.prod ν) := by
            have hmeas : MeasurableSet {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ s'} :=
              measurableSet_le (by fun_prop) measurable_const
            calc 1 - Real.exp (-s')
                = ((ν.prod ν) {w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ s'}).toReal := (gaussian_disk_prob hs').symm
              _ = ∫ z, ({w : ℝ × ℝ | w.1 ^ 2 + w.2 ^ 2 ≤ s'}).indicator (fun _ => (1 : ℝ)) z ∂(ν.prod ν) := by
                  rw [integral_indicator_const _ hmeas, smul_eq_mul, mul_one, Measure.real_def]
              _ ≤ ∫ z, smoothDisk s' η z ∂(ν.prod ν) :=
                  integral_mono (hind_int_G s') (hsd_int_G s') (fun z => hind_le_sd s' z)
          have h4 : (1 - Real.exp (-s)) - (1 - Real.exp (-s')) ≤ η := by
            have hfactor : (1 - Real.exp (-s)) - (1 - Real.exp (-s')) =
                Real.exp (-s') * (1 - Real.exp (-η)) := by
              rw [show -s = -s' + (-η) by dsimp [s']; ring, Real.exp_add]; ring
            rw [hfactor]
            have h1e : 1 - Real.exp (-η) ≤ η := by linarith [Real.add_one_le_exp (-η)]
            have hes : Real.exp (-s') ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have h1e_nn : 0 ≤ 1 - Real.exp (-η) := by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hη0.le)]
            nlinarith [Real.exp_pos (-s')]
          have h5 := hlin_err s' hs' (by linarith)
          have h2' := (abs_le.mp h2).1
          dsimp [Z, Pθ, ν] at h1 h2' h3
          linarith
      rw [abs_le]
      have hpos_r5 : 0 < ρ ^ (1 / 5 : ℝ) := Real.rpow_pos_of_pos hρ_pos _
      constructor <;> linarith

-- 2nd and 4th moments of Rayleigh S = √(-log(1 - v)) under unif01
private lemma rayleigh_moments :
    Integrable (fun v : ℝ => (-Real.log (1 - v))) unif01 ∧
    Integrable (fun v : ℝ => (-Real.log (1 - v)) ^ 2) unif01 ∧
    (∫ v, (-Real.log (1 - v)) ∂unif01 ≤ 2) ∧
    (∫ v, (-Real.log (1 - v)) ^ 2 ∂unif01 ≤ 16) := by
  have hbound2 : ∀ v ∈ Ioo (0 : ℝ) 1, (-Real.log (1 - v)) ^ 2 ≤ 8 * (1 - v) ^ (-(1 / 2 : ℝ)) := by
    intro v hv
    let t := -Real.log (1 - v)
    have ht : 0 ≤ t := neg_nonneg.mpr (Real.log_nonpos (by linarith [hv.2]) (by linarith [hv.1]))
    have hexp : t ^ 2 / 8 ≤ Real.exp (t / 2) := by
      have := Real.sum_le_exp_of_nonneg (show 0 ≤ t / 2 by linarith) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
      norm_num at this; linarith
    have heq : Real.exp (t / 2) = (1 - v) ^ (-(1 / 2 : ℝ)) := by
      dsimp [t]
      rw [Real.rpow_def_of_pos (by linarith [hv.2] : 0 < 1 - v)]
      congr 1; ring
    linarith
  have hbound1 : ∀ v ∈ Ioo (0 : ℝ) 1, -Real.log (1 - v) ≤ 2 * (1 - v) ^ (-(1 / 2 : ℝ)) := by
    intro v hv
    let t := -Real.log (1 - v)
    have ht : 0 ≤ t := neg_nonneg.mpr (Real.log_nonpos (by linarith [hv.2]) (by linarith [hv.1]))
    have hexp : t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
    have heq : Real.exp (t / 2) = (1 - v) ^ (-(1 / 2 : ℝ)) := by
      dsimp [t]
      rw [Real.rpow_def_of_pos (by linarith [hv.2] : 0 < 1 - v)]
      congr 1; ring
    linarith
  have hpow_int : Integrable (fun v : ℝ => (1 - v) ^ (-(1 / 2 : ℝ))) unif01 := by
    rw [unif01_eq_restrict_Ioo]
    have h1 : IntervalIntegrable (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) volume 0 1 :=
      intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    have h2 : IntervalIntegrable (fun v : ℝ => (1 - v) ^ (-(1 / 2 : ℝ))) volume 0 1 := by
      simpa using (h1.comp_sub_left (1 : ℝ)).symm
    exact (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp h2
  have hpow_val : ∫ v, (1 - v) ^ (-(1 / 2 : ℝ)) ∂unif01 = 2 := by
    rw [unif01_eq_restrict_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ => u ^ (-(1 / 2 : ℝ))) (1 : ℝ)]
    rw [sub_zero, sub_self, integral_rpow (Or.inl (by norm_num))]
    norm_num
  have hm_log : Measurable (fun v : ℝ => -Real.log (1 - v)) :=
    (Real.measurable_log.comp (measurable_const.sub measurable_id)).neg
  have h1_int : Integrable (fun v : ℝ => -Real.log (1 - v)) unif01 := by
    refine Integrable.mono' (hpow_int.const_mul 2) hm_log.aestronglyMeasurable ?_
    rw [unif01_eq_restrict_Ioo]
    refine (ae_restrict_mem measurableSet_Ioo).mono fun v hv => ?_
    have ht : 0 ≤ -Real.log (1 - v) := neg_nonneg.mpr (Real.log_nonpos (by linarith [hv.2]) (by linarith [hv.1]))
    rw [Real.norm_eq_abs, abs_of_nonneg ht]
    exact hbound1 v hv
  have h2_int : Integrable (fun v : ℝ => (-Real.log (1 - v)) ^ 2) unif01 := by
    refine Integrable.mono' (hpow_int.const_mul 8) (hm_log.pow_const 2).aestronglyMeasurable ?_
    rw [unif01_eq_restrict_Ioo]
    refine (ae_restrict_mem measurableSet_Ioo).mono fun v hv => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hbound2 v hv
  have h2_val : ∫ v, (-Real.log (1 - v)) ^ 2 ∂unif01 ≤ 16 := by
    calc ∫ v, (-Real.log (1 - v)) ^ 2 ∂unif01
        ≤ ∫ v, 8 * (1 - v) ^ (-(1 / 2 : ℝ)) ∂unif01 := by
          refine integral_mono_ae h2_int (hpow_int.const_mul 8) ?_
          rw [unif01_eq_restrict_Ioo]
          exact (ae_restrict_mem measurableSet_Ioo).mono fun v hv => hbound2 v hv
      _ = 16 := by rw [integral_const_mul, hpow_val]; norm_num
  have h1_val : ∫ v, (-Real.log (1 - v)) ∂unif01 ≤ 2 := by
    rw [unif01_eq_restrict_Ioo, Measure.restrict_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_neg,
      intervalIntegral.integral_comp_sub_left Real.log (1 : ℝ)]
    rw [sub_zero, sub_self, integral_log]
    norm_num
  exact ⟨h1_int, h2_int, h1_val, h2_val⟩

-- Abstract L^2 bound from uniform exp(-R^2) closeness + 4th-moment + sub-Gaussian tail bounds
private lemma radial_l2_tail_abstract {X : Type*} [MeasurableSpace X] (P : Measure X)
    [IsProbabilityMeasure P] (R S : X → ℝ) (hRm : Measurable R) (hSm : Measurable S)
    (hRnn : ∀ p, 0 ≤ R p) (hSnn : ∀ p, 0 ≤ S p)
    (hR4_int : Integrable (fun p => R p ^ 4) P) (hS4_int : Integrable (fun p => S p ^ 4) P)
    (hdiff_int : Integrable (fun p => (R p - S p) ^ 2) P)
    (h4R : ∫ p, R p ^ 4 ∂P ≤ 600) (h4S : ∫ p, S p ^ 4 ∂P ≤ 16)
    {Δ : ℝ} (hΔ_pos : 0 < Δ) (hΔ_lt : Δ < 1 / 12)
    (hexp_diff : ∀ᵐ p ∂P, |Real.exp (-R p ^ 2) - Real.exp (-S p ^ 2)| ≤ 3 * Δ)
    (hmR : ∀ M2, 0 ≤ M2 → (P {p | M2 < R p ^ 2}).toReal ≤ 4 * Real.exp (-M2 / 8))
    (hmS : ∀ M2, 0 ≤ M2 → (P {p | M2 < S p ^ 2}).toReal ≤ Real.exp (-M2 / 8)) :
    ∫ p, (R p - S p) ^ 2 ∂P ≤ 1002 * (6 * Δ) ^ (1 / 32 : ℝ) := by
  have h6Δ_pos : 0 < 6 * Δ := by linarith
  have h6Δ_lt : 6 * Δ < 1 / 2 := by linarith
  let M2 := -(1 / 2 : ℝ) * Real.log (6 * Δ)
  have hM2_pos : 0 < M2 := by
    dsimp [M2]
    have hlog : Real.log (6 * Δ) < 0 := Real.log_neg h6Δ_pos (by linarith)
    linarith
  have hexp_M2 : Real.exp (-M2) = (6 * Δ) ^ (1 / 2 : ℝ) := by
    dsimp [M2]
    rw [Real.rpow_def_of_pos h6Δ_pos]; congr 1; ring
  let Ebad : Set X := {p | M2 < R p ^ 2 ∨ M2 < S p ^ 2}
  have hEbad_meas : MeasurableSet Ebad :=
    (measurableSet_lt measurable_const (hRm.pow_const 2)).union
      (measurableSet_lt measurable_const (hSm.pow_const 2))
  have hgood_pt : ∀ᵐ p ∂P, (R p - S p) ^ 2 ≤
      (3 / 2 : ℝ) * (6 * Δ) ^ (1 / 2 : ℝ) + Ebad.indicator (fun q => (R q - S q) ^ 2) p := by
    filter_upwards [hexp_diff] with p hdiff
    by_cases hpE : p ∈ Ebad
    · rw [Set.indicator_of_mem hpE]
      have : 0 ≤ (3 / 2 : ℝ) * (6 * Δ) ^ (1 / 2 : ℝ) := by positivity
      linarith
    · rw [Set.indicator_of_notMem hpE, add_zero]
      have hnot : R p ^ 2 ≤ M2 ∧ S p ^ 2 ≤ M2 := by
        simp only [Ebad, mem_ofPred_eq, not_or, not_lt] at hpE; exact hpE
      have hmvt : Real.exp (-M2) * |R p ^ 2 - S p ^ 2| ≤
          |Real.exp (-R p ^ 2) - Real.exp (-S p ^ 2)| := by
        have hgen : ∀ x y : ℝ, x ≤ y → y ≤ M2 →
            Real.exp (-M2) * (y - x) ≤ Real.exp (-x) - Real.exp (-y) := fun x y hxy hyM => by
          have h1 : Real.exp (-x) - Real.exp (-y) = Real.exp (-y) * (Real.exp (y - x) - 1) := by
            rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
          rw [h1]
          have h2 : y - x ≤ Real.exp (y - x) - 1 := by linarith [Real.add_one_le_exp (y - x)]
          have h3 : Real.exp (-M2) ≤ Real.exp (-y) := Real.exp_le_exp.mpr (by linarith)
          exact mul_le_mul h3 h2 (by linarith) (Real.exp_pos _).le
        rcases le_total (R p ^ 2) (S p ^ 2) with hle | hle
        · rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub,
            abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))]
          exact hgen _ _ hle hnot.2
        · rw [abs_of_nonneg (sub_nonneg.mpr hle),
            abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (by linarith))), neg_sub]
          exact hgen _ _ hle hnot.1
      have hsq_le : (R p - S p) ^ 2 ≤ |R p ^ 2 - S p ^ 2| := by
        have hRp := hRnn p
        have hSp := hSnn p
        have heq : R p ^ 2 - S p ^ 2 = (R p - S p) * (R p + S p) := by ring
        rw [heq, abs_mul, abs_of_nonneg (show 0 ≤ R p + S p by linarith)]
        calc (R p - S p) ^ 2 = |R p - S p| * |R p - S p| := by rw [← sq_abs, sq]
          _ ≤ |R p - S p| * (R p + S p) := mul_le_mul_of_nonneg_left
              (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_nonneg _)
      have hdiv : |R p ^ 2 - S p ^ 2| ≤ 3 * Δ / (6 * Δ) ^ (1 / 2 : ℝ) := by
        rw [le_div_iff₀ (Real.rpow_pos_of_pos h6Δ_pos _), mul_comm, ← hexp_M2]
        exact le_trans hmvt hdiff
      have hsimp : 3 * Δ / (6 * Δ) ^ (1 / 2 : ℝ) = (1 / 2 : ℝ) * (6 * Δ) ^ (1 / 2 : ℝ) := by
        have hsq : (6 * Δ) ^ (1 / 2 : ℝ) * (6 * Δ) ^ (1 / 2 : ℝ) = 6 * Δ := by
          rw [← Real.rpow_add h6Δ_pos]; norm_num
        rw [div_eq_iff (Real.rpow_pos_of_pos h6Δ_pos _).ne']
        linarith
      have h6nn : 0 ≤ (6 * Δ) ^ (1 / 2 : ℝ) := by positivity
      linarith
  have hEbad_prob : (P Ebad).toReal ≤ 5 * (6 * Δ) ^ (1 / 16 : ℝ) := by
    have hun : P Ebad ≤ P {p | M2 < R p ^ 2} + P {p | M2 < S p ^ 2} := measure_union_le _ _
    have htoR := ENNReal.toReal_mono (by finiteness) hun
    rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at htoR
    have hexp8 : Real.exp (-M2 / 8) = (6 * Δ) ^ (1 / 16 : ℝ) := by
      dsimp [M2]; rw [Real.rpow_def_of_pos h6Δ_pos]; congr 1; ring
    have hR1 := hmR M2 hM2_pos.le
    have hS1 := hmS M2 hM2_pos.le
    rw [hexp8] at hR1 hS1
    linarith
  let tCS := (6 * Δ) ^ (1 / 32 : ℝ)
  have htCS_pos : 0 < tCS := Real.rpow_pos_of_pos h6Δ_pos _
  have hEbad_int : ∫ p, Ebad.indicator (fun q => (R q - S q) ^ 2) p ∂P ≤
      1000 * (6 * Δ) ^ (1 / 32 : ℝ) := by
    have hpt : ∀ p, Ebad.indicator (fun q => (R q - S q) ^ 2) p ≤
        tCS * (R p ^ 4 + S p ^ 4) + (4 / tCS) * Ebad.indicator (fun _ => (1 : ℝ)) p := fun p => by
      by_cases hp : p ∈ Ebad
      · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, mul_one]
        have h1 : (R p - S p) ^ 2 ≤ 2 * (R p ^ 2 + S p ^ 2) := by
          nlinarith [sq_nonneg (R p + S p)]
        have h2 : (R p ^ 2 + S p ^ 2) ^ 2 ≤ 2 * (R p ^ 4 + S p ^ 4) := by
          nlinarith [sq_nonneg (R p ^ 2 - S p ^ 2)]
        have h3 : 2 * (R p ^ 2 + S p ^ 2) ≤
            tCS * (R p ^ 2 + S p ^ 2) ^ 2 / 2 + 2 / tCS := by
          have := sq_nonneg (Real.sqrt (tCS / 2) * (R p ^ 2 + S p ^ 2) - Real.sqrt (2 / tCS))
          have hmul : Real.sqrt (tCS / 2) * Real.sqrt (2 / tCS) = 1 := by
            rw [← Real.sqrt_mul (by positivity), show tCS / 2 * (2 / tCS) = 1 by field_simp, Real.sqrt_one]
          have hsq1 : Real.sqrt (tCS / 2) ^ 2 = tCS / 2 := Real.sq_sqrt (by positivity)
          have hsq2 : Real.sqrt (2 / tCS) ^ 2 = 2 / tCS := Real.sq_sqrt (by positivity)
          nlinarith [mul_pow (Real.sqrt (tCS / 2)) (R p ^ 2 + S p ^ 2) 2]
        have h4 : tCS * (R p ^ 2 + S p ^ 2) ^ 2 / 2 ≤ tCS * (R p ^ 4 + S p ^ 4) := by
          nlinarith [htCS_pos]
        have h5 : (2 : ℝ) / tCS ≤ 4 / tCS :=
          div_le_div_of_nonneg_right (by norm_num) htCS_pos.le
        linarith
      · rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp, mul_zero, add_zero]
        positivity
    have hRS4_int : Integrable (fun p => tCS * (R p ^ 4 + S p ^ 4)) P :=
      (hR4_int.add hS4_int).const_mul tCS
    have hInd_int : Integrable (fun p => (4 / tCS) * Ebad.indicator (fun _ => (1 : ℝ)) p) P :=
      ((integrable_const (1 : ℝ)).indicator hEbad_meas).const_mul _
    have hRHS_int : Integrable (fun p =>
        tCS * (R p ^ 4 + S p ^ 4) + (4 / tCS) * Ebad.indicator (fun _ => (1 : ℝ)) p) P :=
      hRS4_int.add hInd_int
    have hstep1 : ∫ p, Ebad.indicator (fun q => (R q - S q) ^ 2) p ∂P ≤
        tCS * (∫ p, R p ^ 4 ∂P + ∫ p, S p ^ 4 ∂P) + (4 / tCS) * (P Ebad).toReal := by
      calc ∫ p, Ebad.indicator (fun q => (R q - S q) ^ 2) p ∂P
          ≤ ∫ p, (tCS * (R p ^ 4 + S p ^ 4) + (4 / tCS) * Ebad.indicator (fun _ => (1 : ℝ)) p) ∂P :=
            integral_mono (hdiff_int.indicator hEbad_meas) hRHS_int hpt
        _ = tCS * (∫ p, R p ^ 4 ∂P + ∫ p, S p ^ 4 ∂P) + (4 / tCS) * (P Ebad).toReal := by
            rw [integral_add hRS4_int hInd_int,
              integral_const_mul, integral_add hR4_int hS4_int,
              integral_const_mul, integral_indicator_const _ hEbad_meas, smul_eq_mul, mul_one,
              Measure.real_def]
    have hstep2 : tCS * (∫ p, R p ^ 4 ∂P + ∫ p, S p ^ 4 ∂P) + (4 / tCS) * (P Ebad).toReal ≤
        tCS * (600 + 16) + (4 / tCS) * (5 * (6 * Δ) ^ (1 / 16 : ℝ)) :=
      add_le_add (mul_le_mul_of_nonneg_left (add_le_add h4R h4S) htCS_pos.le)
        (mul_le_mul_of_nonneg_left hEbad_prob (by positivity))
    have hdiv_pow : (6 * Δ) ^ (1 / 16 : ℝ) / tCS = (6 * Δ) ^ (1 / 32 : ℝ) := by
      dsimp [tCS]; rw [← Real.rpow_sub h6Δ_pos]; norm_num
    have hstep3 : tCS * (600 + 16) + (4 / tCS) * (5 * (6 * Δ) ^ (1 / 16 : ℝ)) =
        636 * (6 * Δ) ^ (1 / 32 : ℝ) := by
      calc tCS * (600 + 16) + 4 / tCS * (5 * (6 * Δ) ^ (1 / 16 : ℝ))
          = 616 * tCS + 20 * ((6 * Δ) ^ (1 / 16 : ℝ) / tCS) := by ring
        _ = 636 * (6 * Δ) ^ (1 / 32 : ℝ) := by rw [hdiv_pow]; dsimp [tCS]; ring
    have hnn32 : 0 ≤ (6 * Δ) ^ (1 / 32 : ℝ) := by positivity
    linarith
  have h1 : ∫ p, (R p - S p) ^ 2 ∂P ≤
      (3 / 2 : ℝ) * (6 * Δ) ^ (1 / 2 : ℝ) + ∫ p, Ebad.indicator (fun q => (R q - S q) ^ 2) p ∂P := by
    calc ∫ p, (R p - S p) ^ 2 ∂P
        ≤ ∫ p, ((3 / 2 : ℝ) * (6 * Δ) ^ (1 / 2 : ℝ) +
            Ebad.indicator (fun q => (R q - S q) ^ 2) p) ∂P :=
          integral_mono_ae hdiff_int ((integrable_const _).add (hdiff_int.indicator hEbad_meas)) hgood_pt
      _ = (3 / 2 : ℝ) * (6 * Δ) ^ (1 / 2 : ℝ) +
            ∫ p, Ebad.indicator (fun q => (R q - S q) ^ 2) p ∂P := by
          rw [integral_add (integrable_const _) (hdiff_int.indicator hEbad_meas)]; simp
  have hpow_le : (6 * Δ) ^ (1 / 2 : ℝ) ≤ (6 * Δ) ^ (1 / 32 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge h6Δ_pos (by linarith) (by norm_num)
  linarith

-- Basic L^2 radial coupling bound (holds for all unit-L^2 weights, no smallness assumption)
private lemma radial_l2_basic {m : ℕ} (c : Fin m → ℝ) (hsum : ∑ j, (c j) ^ 2 = 1) :
    let Pθ := Measure.pi fun _ : Fin m => unif2pi
    let R0 : (Fin m → ℝ) → ℝ := fun θ =>
      Real.sqrt ((∑ j, c j * Real.cos (θ j)) ^ 2 + (∑ j, c j * Real.sin (θ j)) ^ 2)
    let V : (Fin m → ℝ) × ℝ → ℝ := randQuantile Pθ R0
    let S : (Fin m → ℝ) × ℝ → ℝ := fun p => Real.sqrt (-Real.log (1 - V p))
    Integrable (fun p => (R0 p.1 - S p) ^ 2) (Pθ.prod unif01) ∧
      ∫ p, (R0 p.1 - S p) ^ 2 ∂(Pθ.prod unif01) ≤ 54 := by
  intro Pθ R0 V S
  let P := Pθ.prod unif01
  let Z : (Fin m → ℝ) → ℝ × ℝ := fun θ => (∑ j, c j * Real.cos (θ j), ∑ j, c j * Real.sin (θ j))
  have hR0_m : Measurable R0 := by fun_prop
  have hV_m : Measurable V := measurable_randQuantile Pθ R0 hR0_m
  have hV_mp : MeasurePreserving V P unif01 := ⟨hV_m, randomized_cdf_uniform Pθ R0 hR0_m⟩
  have hrm := rayleigh_moments
  have hm_nlog : Measurable (fun v : ℝ => -Real.log (1 - v)) := by fun_prop
  have hS_m : Measurable S := (hm_nlog.comp hV_m).sqrt
  let M_b := ∑ j : Fin m, |c j|
  have hR0_bdd : ∀ θ, R0 θ ≤ Real.sqrt 2 * M_b := fun θ => by
    have h1 : |∑ j, c j * Real.cos (θ j)| ≤ M_b := by
      calc |∑ j, c j * Real.cos (θ j)| ≤ ∑ j, |c j * Real.cos (θ j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |c j| := Finset.sum_le_sum fun j _ => by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have h2 : |∑ j, c j * Real.sin (θ j)| ≤ M_b := by
      calc |∑ j, c j * Real.sin (θ j)| ≤ ∑ j, |c j * Real.sin (θ j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, |c j| := Finset.sum_le_sum fun j _ => by
            rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
    have hsq : (∑ j, c j * Real.cos (θ j)) ^ 2 + (∑ j, c j * Real.sin (θ j)) ^ 2 ≤ 2 * M_b ^ 2 := by
      have ha : (∑ j, c j * Real.cos (θ j)) ^ 2 ≤ M_b ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hb : (∑ j, c j * Real.sin (θ j)) ^ 2 ≤ M_b ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
      linarith
    calc R0 θ ≤ Real.sqrt (2 * M_b ^ 2) := Real.sqrt_le_sqrt hsq
      _ = Real.sqrt 2 * M_b := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  have hR2_int : Integrable (fun p : (Fin m → ℝ) × ℝ => R0 p.1 ^ 2) P :=
    Integrable.of_bound (by fun_prop) ((Real.sqrt 2 * M_b) ^ 2) (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hR0_bdd p.1) 2)
  have hR4_int : Integrable (fun p : (Fin m → ℝ) × ℝ => R0 p.1 ^ 4) P :=
    Integrable.of_bound (by fun_prop) ((Real.sqrt 2 * M_b) ^ 4) (ae_of_all _ fun p => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hR0_bdd p.1) 4)
  have hV_Ioo : ∀ᵐ p ∂P, V p ∈ Ioo (0 : ℝ) 1 := by
    rw [ae_iff]
    have hcompl : {p | V p ∉ Ioo (0 : ℝ) 1} = V ⁻¹' (Ioo (0 : ℝ) 1)ᶜ := rfl
    rw [hcompl, ← Measure.map_apply hV_m measurableSet_Ioo.compl, hV_mp.map_eq,
      unif01_eq_restrict_Ioo, Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self,
      measure_empty]
  have hS2_ae : (fun p => S p ^ 2) =ᵐ[P] fun p => -Real.log (1 - V p) := by
    filter_upwards [hV_Ioo] with p hp
    dsimp [S]
    exact Real.sq_sqrt (neg_nonneg.mpr (Real.log_nonpos (by linarith [hp.2]) (by linarith [hp.1])))
  have hS2_int : Integrable (fun p => S p ^ 2) P :=
    (hV_mp.integrable_comp_of_integrable hrm.1).congr hS2_ae.symm
  have hdiff_int : Integrable (fun p => (R0 p.1 - S p) ^ 2) P :=
    Integrable.mono' ((hR2_int.add hS2_int).const_mul 2)
      (((hR0_m.comp measurable_fst).sub hS_m).pow_const 2).aestronglyMeasurable (ae_of_all _ fun p => by
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      nlinarith [sq_nonneg (R0 p.1 + S p)])
  refine ⟨hdiff_int, ?_⟩
  have hER2 : ∫ p, R0 p.1 ^ 2 ∂P ≤ 25 := by
    have h4 : ∫ p, R0 p.1 ^ 4 ∂P ≤ 600 := by
      rw [mp_integral_comp measurePreserving_fst (g := fun θ => R0 θ ^ 4) (by fun_prop)]
      have heq : ∀ θ, R0 θ ^ 4 = ((Z θ).1 ^ 2 + (Z θ).2 ^ 2) ^ 2 := fun θ => by
        dsimp [R0, Z]
        rw [show Real.sqrt ((∑ j, c j * Real.cos (θ j)) ^ 2 + (∑ j, c j * Real.sin (θ j)) ^ 2) ^ 4 =
          (Real.sqrt ((∑ j, c j * Real.cos (θ j)) ^ 2 + (∑ j, c j * Real.sin (θ j)) ^ 2) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (by positivity)]
      simp_rw [heq]
      exact walk_fourth_moment_le c hsum
    calc ∫ p, R0 p.1 ^ 2 ∂P ≤ ∫ p, (12 + R0 p.1 ^ 4 / 48) ∂P :=
          integral_mono hR2_int ((integrable_const 12).add (hR4_int.div_const 48)) fun p => by
            dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (R0 p.1 ^ 2 - 24)]
      _ = 12 + (∫ p, R0 p.1 ^ 4 ∂P) / 48 := by
          rw [integral_add (integrable_const 12) (hR4_int.div_const 48), integral_div]; simp
      _ ≤ 25 := by linarith
  have hES2 : ∫ p, S p ^ 2 ∂P ≤ 2 := by
    rw [integral_congr_ae hS2_ae, mp_integral_comp hV_mp (g := fun v => -Real.log (1 - v)) hm_nlog.aestronglyMeasurable]
    exact hrm.2.2.1
  calc ∫ p, (R0 p.1 - S p) ^ 2 ∂P
      ≤ ∫ p, 2 * (R0 p.1 ^ 2 + S p ^ 2) ∂P :=
        integral_mono hdiff_int ((hR2_int.add hS2_int).const_mul 2) fun p => by
          dsimp only [Pi.add_apply]; nlinarith [sq_nonneg (R0 p.1 + S p)]
    _ = 2 * (∫ p, R0 p.1 ^ 2 ∂P + ∫ p, S p ^ 2 ∂P) := by
        rw [integral_const_mul, integral_add hR2_int hS2_int]
    _ ≤ 54 := by linarith

-- L2 coupling bound for the 1D randomized quantile coupling between R and S
private lemma radial_l2_coupling {m : ℕ} (c : Fin m → ℝ) (hc_nn : ∀ j, 0 ≤ c j)
    (hsum : ∑ j, (c j) ^ 2 = 1) {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ : ∀ j, c j ≤ ρ) :
    let Pθ := Measure.pi fun _ : Fin m => unif2pi
    let R0 : (Fin m → ℝ) → ℝ := fun θ =>
      Real.sqrt ((∑ j, c j * Real.cos (θ j)) ^ 2 + (∑ j, c j * Real.sin (θ j)) ^ 2)
    let V : (Fin m → ℝ) × ℝ → ℝ := randQuantile Pθ R0
    let S : (Fin m → ℝ) × ℝ → ℝ := fun p => Real.sqrt (-Real.log (1 - V p))
    Integrable (fun p => (R0 p.1 - S p) ^ 2) (Pθ.prod unif01) ∧
    ∫ p, (R0 p.1 - S p) ^ 2 ∂(Pθ.prod unif01) ≤ (10 ^ 5 : ℝ) * ρ ^ (1 / 160 : ℝ) := by
  intro Pθ R0 V S
  let P := Pθ.prod unif01
  have hbasic := radial_l2_basic c hsum
  refine ⟨hbasic.1, ?_⟩
  let Δ := (10 ^ 8 : ℝ) * ρ ^ (1 / 5 : ℝ)
  have hΔ_pos : 0 < Δ := by positivity
  by_cases hΔ_big : (1 / 12 : ℝ) ≤ Δ
  · have hρ_lo : (10 ^ (-10 : ℝ) : ℝ) ≤ ρ ^ (1 / 5 : ℝ) := by
      have h1 : (1 / 12 : ℝ) / (10 ^ 8 : ℝ) ≤ ρ ^ (1 / 5 : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]; linarith
      have h2 : (10 : ℝ) ^ (-10 : ℝ) ≤ (1 / 12 : ℝ) / (10 ^ 8 : ℝ) := by
        rw [show (-10 : ℝ) = -((10 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by norm_num),
          Real.rpow_natCast]
        norm_num
      linarith
    have hρ_160 : (10 : ℝ) ^ (-(10 / 32 : ℝ)) ≤ ρ ^ (1 / 160 : ℝ) := by
      have := Real.rpow_le_rpow (by positivity) hρ_lo (show (0 : ℝ) ≤ 1 / 32 by norm_num)
      rw [← Real.rpow_mul (by norm_num), ← Real.rpow_mul hρ_pos.le] at this
      have he1 : -(10 / 32 : ℝ) = (-10 : ℝ) * (1 / 32 : ℝ) := by norm_num
      have he2 : (1 / 160 : ℝ) = (1 / 5 : ℝ) * (1 / 32 : ℝ) := by norm_num
      rw [he1, he2]; exact this
    have h10_ge : (1 / 10 : ℝ) ≤ (10 : ℝ) ^ (-(10 / 32 : ℝ)) := by
      have h1 : (10 : ℝ) ^ (-1 : ℝ) ≤ (10 : ℝ) ^ (-(10 / 32 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      simpa [Real.rpow_neg_one] using h1
    linarith [hbasic.2]
  · push Not at hΔ_big
    let Z : (Fin m → ℝ) → ℝ × ℝ := fun θ => (∑ j, c j * Real.cos (θ j), ∑ j, c j * Real.sin (θ j))
    have hR0_m : Measurable R0 := by fun_prop
    have hV_m : Measurable V := measurable_randQuantile Pθ R0 hR0_m
    have hV_mp : MeasurePreserving V P unif01 := ⟨hV_m, randomized_cdf_uniform Pθ R0 hR0_m⟩
    have hrm := rayleigh_moments
    have hm_nlog : Measurable (fun v : ℝ => -Real.log (1 - v)) := by fun_prop
    have hS_m : Measurable S := (hm_nlog.comp hV_m).sqrt
    let M_b := ∑ j : Fin m, |c j|
    have hR0_bdd : ∀ θ, R0 θ ≤ Real.sqrt 2 * M_b := fun θ => by
      have h1 : |∑ j, c j * Real.cos (θ j)| ≤ M_b := by
        calc |∑ j, c j * Real.cos (θ j)| ≤ ∑ j, |c j * Real.cos (θ j)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j, |c j| := Finset.sum_le_sum fun j _ => by
              rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      have h2 : |∑ j, c j * Real.sin (θ j)| ≤ M_b := by
        calc |∑ j, c j * Real.sin (θ j)| ≤ ∑ j, |c j * Real.sin (θ j)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j, |c j| := Finset.sum_le_sum fun j _ => by
              rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)
      have hsq : (∑ j, c j * Real.cos (θ j)) ^ 2 + (∑ j, c j * Real.sin (θ j)) ^ 2 ≤ 2 * M_b ^ 2 := by
        have ha : (∑ j, c j * Real.cos (θ j)) ^ 2 ≤ M_b ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
        have hb : (∑ j, c j * Real.sin (θ j)) ^ 2 ≤ M_b ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
        linarith
      calc R0 θ ≤ Real.sqrt (2 * M_b ^ 2) := Real.sqrt_le_sqrt hsq
        _ = Real.sqrt 2 * M_b := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _)]
    have hR4_int : Integrable (fun p : (Fin m → ℝ) × ℝ => R0 p.1 ^ 4) P :=
      Integrable.of_bound (by fun_prop) ((Real.sqrt 2 * M_b) ^ 4) (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (hR0_bdd p.1) 4)
    have hV_Ioo : ∀ᵐ p ∂P, V p ∈ Ioo (0 : ℝ) 1 := by
      rw [ae_iff]
      have hcompl : {p | V p ∉ Ioo (0 : ℝ) 1} = V ⁻¹' (Ioo (0 : ℝ) 1)ᶜ := rfl
      rw [hcompl, ← Measure.map_apply hV_m measurableSet_Ioo.compl, hV_mp.map_eq,
        unif01_eq_restrict_Ioo, Measure.restrict_apply measurableSet_Ioo.compl, compl_inter_self,
        measure_empty]
    have hS2_ae : (fun p => S p ^ 2) =ᵐ[P] fun p => -Real.log (1 - V p) := by
      filter_upwards [hV_Ioo] with p hp
      dsimp [S]
      exact Real.sq_sqrt (neg_nonneg.mpr (Real.log_nonpos (by linarith [hp.2]) (by linarith [hp.1])))
    have hS4_ae : (fun p => S p ^ 4) =ᵐ[P] fun p => (-Real.log (1 - V p)) ^ 2 := by
      filter_upwards [hS2_ae] with p hp
      calc S p ^ 4 = (S p ^ 2) ^ 2 := by ring
        _ = (-Real.log (1 - V p)) ^ 2 := by rw [hp]
    have hS4_int : Integrable (fun p => S p ^ 4) P :=
      (hV_mp.integrable_comp_of_integrable hrm.2.1).congr hS4_ae.symm
    have h4R : ∫ p, R0 p.1 ^ 4 ∂P ≤ 600 := by
      rw [mp_integral_comp measurePreserving_fst (g := fun θ => R0 θ ^ 4) (by fun_prop)]
      have heq : ∀ θ, R0 θ ^ 4 = ((Z θ).1 ^ 2 + (Z θ).2 ^ 2) ^ 2 := fun θ => by
        dsimp [R0, Z]
        rw [show Real.sqrt ((∑ j, c j * Real.cos (θ j)) ^ 2 + (∑ j, c j * Real.sin (θ j)) ^ 2) ^ 4 =
          (Real.sqrt ((∑ j, c j * Real.cos (θ j)) ^ 2 + (∑ j, c j * Real.sin (θ j)) ^ 2) ^ 2) ^ 2 by ring,
          Real.sq_sqrt (by positivity)]
      simp_rw [heq]; exact walk_fourth_moment_le c hsum
    have h4S : ∫ p, S p ^ 4 ∂P ≤ 16 := by
      rw [integral_congr_ae hS4_ae,
        mp_integral_comp hV_mp (g := fun v => (-Real.log (1 - v)) ^ 2) (hm_nlog.pow_const 2).aestronglyMeasurable]
      exact hrm.2.2.2
    have hjump : ∀ t ≥ 0, cdfAt Pθ R0 t - cdfLeft Pθ R0 t ≤ 2 * Δ := by
      intro t ht
      have hseq : ∀ n : ℕ, cdfAt Pθ R0 t - cdfAt Pθ R0 (t - 1 / ((n : ℝ) + 1)) ≤
          2 * Δ + ((1 - Real.exp (-t ^ 2)) - (1 - Real.exp (-(max 0 (t - 1 / ((n : ℝ) + 1))) ^ 2))) := by
        intro n
        have h1 := (abs_le.mp (radial_cdf_diff c hc_nn hsum hρ_pos hρ t ht)).2
        by_cases htm : 0 ≤ t - 1 / ((n : ℝ) + 1)
        · have h2 := (abs_le.mp (radial_cdf_diff c hc_nn hsum hρ_pos hρ (t - 1 / ((n : ℝ) + 1)) htm)).1
          rw [max_eq_right htm]; linarith
        · push Not at htm
          have h2 : cdfAt Pθ R0 (t - 1 / ((n : ℝ) + 1)) = 0 := by
            have hemp : {θ | R0 θ ≤ t - 1 / ((n : ℝ) + 1)} = ∅ := by
              ext θ; simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
              exact lt_of_lt_of_le htm (Real.sqrt_nonneg _)
            rw [cdfAt, hemp, measure_empty, ENNReal.toReal_zero]
          rw [h2, max_eq_left htm.le]
          simp only [zero_pow (by norm_num : 2 ≠ 0), neg_zero, Real.exp_zero, sub_self, sub_zero]
          linarith
      have htend_L : Tendsto (fun n : ℕ => cdfAt Pθ R0 t - cdfAt Pθ R0 (t - 1 / ((n : ℝ) + 1)))
          atTop (𝓝 (cdfAt Pθ R0 t - cdfLeft Pθ R0 t)) :=
        tendsto_const_nhds.sub (cdfLeft_eq_tendsto Pθ R0 t)
      have htend_R : Tendsto (fun n : ℕ =>
          2 * Δ + ((1 - Real.exp (-t ^ 2)) - (1 - Real.exp (-(max 0 (t - 1 / ((n : ℝ) + 1))) ^ 2))))
          atTop (𝓝 (2 * Δ)) := by
        have ht1 : Tendsto (fun n : ℕ => t - 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
          have h := tendsto_const_nhds (x := t) |>.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
          simpa using h
        have ht2 : Tendsto (fun n : ℕ => max 0 (t - 1 / ((n : ℝ) + 1))) atTop (𝓝 t) := by
          have hc_max : Continuous (fun x : ℝ => max (0 : ℝ) x) := continuous_const.max continuous_id
          have h := hc_max.continuousAt.tendsto.comp ht1
          simpa [max_eq_right ht, Function.comp_def] using h
        have ht3 : Tendsto (fun n : ℕ =>
            2 * Δ + ((1 - Real.exp (-t ^ 2)) - (1 - Real.exp (-(max 0 (t - 1 / ((n : ℝ) + 1))) ^ 2))))
            atTop (𝓝 (2 * Δ + ((1 - Real.exp (-t ^ 2)) - (1 - Real.exp (-t ^ 2))))) := by
          have hc : Continuous (fun x : ℝ => 2 * Δ + ((1 - Real.exp (-t ^ 2)) - (1 - Real.exp (-x ^ 2)))) := by
            fun_prop
          exact hc.continuousAt.tendsto.comp ht2
        simpa using ht3
      exact le_of_tendsto_of_tendsto htend_L htend_R (Eventually.of_forall hseq)
    have hu_Icc : ∀ᵐ p : (Fin m → ℝ) × ℝ ∂P, p.2 ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff]
      have hset : {p : (Fin m → ℝ) × ℝ | p.2 ∉ Icc (0 : ℝ) 1} = Prod.snd ⁻¹' (Icc (0 : ℝ) 1)ᶜ := rfl
      rw [hset, ← Measure.map_apply measurable_snd measurableSet_Icc.compl,
        measurePreserving_snd.map_eq, unif01_eq_restrict, Measure.restrict_apply measurableSet_Icc.compl,
        compl_inter_self, measure_empty]
    have hexp_diff : ∀ᵐ p ∂P, |Real.exp (-R0 p.1 ^ 2) - Real.exp (-S p ^ 2)| ≤ 3 * Δ := by
      filter_upwards [hV_Ioo, hu_Icc, hS2_ae] with p hpV hpu hpS2
      have hRnn : 0 ≤ R0 p.1 := Real.sqrt_nonneg _
      have hV_lo : cdfLeft Pθ R0 (R0 p.1) ≤ V p := by
        dsimp [V, randQuantile]
        have := sub_nonneg.mpr (cdfLeft_le_cdfAt Pθ R0 (R0 p.1))
        nlinarith [hpu.1]
      have hV_hi : V p ≤ cdfAt Pθ R0 (R0 p.1) := by
        dsimp [V, randQuantile]
        have := sub_nonneg.mpr (cdfLeft_le_cdfAt Pθ R0 (R0 p.1))
        nlinarith [hpu.2]
      have hcdf_d := radial_cdf_diff c hc_nn hsum hρ_pos hρ (R0 p.1) hRnn
      have hj := hjump (R0 p.1) hRnn
      have hS_exp : Real.exp (-S p ^ 2) = 1 - V p := by
        rw [hpS2, neg_neg, Real.exp_log (by linarith [hpV.2])]
      rw [hS_exp]
      have heq : Real.exp (-R0 p.1 ^ 2) - (1 - V p) =
          (V p - cdfAt Pθ R0 (R0 p.1)) + (cdfAt Pθ R0 (R0 p.1) - (1 - Real.exp (-R0 p.1 ^ 2))) := by ring
      rw [heq]
      have h1 : |V p - cdfAt Pθ R0 (R0 p.1)| ≤ 2 * Δ := abs_le.mpr ⟨by linarith, by linarith⟩
      calc |(V p - cdfAt Pθ R0 (R0 p.1)) + (cdfAt Pθ R0 (R0 p.1) - (1 - Real.exp (-R0 p.1 ^ 2)))|
          ≤ |V p - cdfAt Pθ R0 (R0 p.1)| + |cdfAt Pθ R0 (R0 p.1) - (1 - Real.exp (-R0 p.1 ^ 2))| :=
            abs_add_le _ _
        _ ≤ 2 * Δ + Δ := add_le_add h1 hcdf_d
        _ = 3 * Δ := by ring
    have hmR : ∀ M2, 0 ≤ M2 → (P {p | M2 < R0 p.1 ^ 2}).toReal ≤ 4 * Real.exp (-M2 / 8) := by
      intro M2 hM2
      have hpre : {p : (Fin m → ℝ) × ℝ | M2 < R0 p.1 ^ 2} =
          Prod.fst ⁻¹' {θ | M2 < (Z θ).1 ^ 2 + (Z θ).2 ^ 2} := by
        ext p
        simp only [mem_ofPred_eq, mem_preimage, R0, Z]
        rw [Real.sq_sqrt (by positivity)]
      rw [hpre, ← Measure.map_apply measurable_fst (measurableSet_lt measurable_const (by fun_prop)),
        measurePreserving_fst.map_eq]
      exact subgaussian_walk_tail c hsum hM2
    have hmS : ∀ M2, 0 ≤ M2 → (P {p | M2 < S p ^ 2}).toReal ≤ Real.exp (-M2 / 8) := by
      intro M2 hM2
      have hsub : {p | M2 < S p ^ 2} ∩ {p | V p ∈ Ioo (0 : ℝ) 1} ⊆
          V ⁻¹' Ioi (1 - Real.exp (-M2)) := by
        intro p ⟨(hgt : M2 < S p ^ 2), (hv : V p ∈ Ioo (0 : ℝ) 1)⟩
        show 1 - Real.exp (-M2) < V p
        have hsq : S p ^ 2 = -Real.log (1 - V p) := by
          dsimp [S]; exact Real.sq_sqrt (neg_nonneg.mpr (Real.log_nonpos (by linarith [hv.2]) (by linarith [hv.1])))
        rw [hsq] at hgt
        have hlog : Real.log (1 - V p) < -M2 := by linarith
        have hexp : 1 - V p < Real.exp (-M2) := by
          have := Real.exp_lt_exp.mpr hlog; rwa [Real.exp_log (by linarith [hv.2])] at this
        linarith
      have h1 : P {p | M2 < S p ^ 2} = P ({p | M2 < S p ^ 2} ∩ {p | V p ∈ Ioo (0 : ℝ) 1}) :=
        (measure_inter_ae_right (ae_iff.mp hV_Ioo)).symm
      have h2 : P (V ⁻¹' Ioi (1 - Real.exp (-M2))) = ENNReal.ofReal (Real.exp (-M2)) := by
        rw [← Measure.map_apply hV_m measurableSet_Ioi, hV_mp.map_eq,
          unif01_eq_restrict, Measure.restrict_apply measurableSet_Ioi]
        have heq : Ioi (1 - Real.exp (-M2)) ∩ Icc (0 : ℝ) 1 = Ioc (1 - Real.exp (-M2)) 1 := by
          ext x; simp only [mem_inter_iff, mem_Ioi, mem_Icc, mem_Ioc]
          have hge0 : 0 ≤ 1 - Real.exp (-M2) := by linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr hM2)]
          exact ⟨fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩, fun ⟨h1, h2⟩ => ⟨h1, by linarith, h2⟩⟩
        rw [heq, Real.volume_Ioc]; ring_nf
      have hle : (P {p | M2 < S p ^ 2}).toReal ≤ Real.exp (-M2) := by
        rw [h1]
        have hm := ENNReal.toReal_mono (measure_ne_top P _) (measure_mono hsub)
        rw [h2, ENNReal.toReal_ofReal (Real.exp_pos _).le] at hm
        exact hm
      exact le_trans hle (Real.exp_le_exp.mpr (by linarith))
    have htotal := radial_l2_tail_abstract P (fun p => R0 p.1) S (hR0_m.comp measurable_fst) hS_m
      (fun p => Real.sqrt_nonneg _) (fun p => Real.sqrt_nonneg _) hR4_int hS4_int hbasic.1
      h4R h4S hΔ_pos hΔ_big hexp_diff hmR hmS
    have h6c : (6 * Δ) ^ (1 / 32 : ℝ) ≤ 4 * ρ ^ (1 / 160 : ℝ) := by
      dsimp [Δ]
      rw [show (6 : ℝ) * (10 ^ 8 * ρ ^ (1 / 5 : ℝ)) = (6 * 10 ^ 8) * ρ ^ (1 / 5 : ℝ) by ring,
        Real.mul_rpow (by norm_num) (Real.rpow_nonneg hρ_pos.le _),
        ← Real.rpow_mul hρ_pos.le, show (1 / 5 : ℝ) * (1 / 32) = 1 / 160 by norm_num]
      have hle4 : ((6 : ℝ) * 10 ^ 8) ^ (1 / 32 : ℝ) ≤ 4 := by
        have h1 : (6 : ℝ) * 10 ^ 8 ≤ 4 ^ 32 := by norm_num
        calc ((6 : ℝ) * 10 ^ 8) ^ (1 / 32 : ℝ) ≤ ((4 : ℝ) ^ (32 : ℕ)) ^ (1 / 32 : ℝ) :=
              Real.rpow_le_rpow (by norm_num) h1 (by norm_num)
          _ = 4 := by rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      exact mul_le_mul_of_nonneg_right hle4 (Real.rpow_nonneg hρ_pos.le _)
    dsimp only [P] at htotal
    have hρnn : 0 ≤ ρ ^ (1 / 160 : ℝ) := by positivity
    linarith


-- ============================================================================
-- Section 4: Block partition, per-block coupling space, exact laws, L^2 bound
-- ============================================================================

private abbrev BlockId := ℕ ⊕ (ℕ × ℕ)

private noncomputable def blockK (n : ℕ) : ℕ := ⌊Real.log (n : ℝ)⌋₊

private noncomputable def blockJ (n : ℕ) : ℕ :=
  ⌊(Real.log (n : ℝ) - (blockK n : ℝ)) * ((blockK n : ℝ) ^ 3)⌋₊

private noncomputable def blockKey (n : ℕ) : ℕ × ℕ := (blockK n, blockJ n)

private noncomputable def anchor (k j : ℕ) : ℝ :=
  (k : ℝ) + (j : ℝ) / ((k : ℝ) ^ 3)

private noncomputable def owner (p : ℕ) : BlockId :=
  if p.Prime ∧ 3 ≤ p then Sum.inr (blockKey p) else Sum.inl p

private noncomputable def blockMembers (b : BlockId) : Finset ℕ :=
  match b with
  | Sum.inl p => if p.Prime ∧ 3 ≤ p then ∅ else {p}
  | Sum.inr kj =>
      (Finset.range (3 ^ (kj.1 + 1))).filter (fun p => p.Prime ∧ 3 ≤ p ∧ blockKey p = kj)

private abbrev Elem (b : BlockId) := {p : ℕ // p ∈ blockMembers b}

private lemma exp_one_lt_three : Real.exp 1 < 3 :=
  lt_trans Real.exp_one_lt_d9 (by norm_num)

private lemma blockK_ge_one {n : ℕ} (hn : 3 ≤ n) : 1 ≤ blockK n := by
  unfold blockK
  apply Nat.le_floor
  have h3 : Real.exp 1 < (n : ℝ) := lt_of_lt_of_le exp_one_lt_three (by exact_mod_cast hn)
  have hlog := Real.log_lt_log (Real.exp_pos 1) h3
  rw [Real.log_exp] at hlog
  exact_mod_cast hlog.le

private lemma exp_blockK_le {n : ℕ} (hn : 3 ≤ n) :
    Real.exp (blockK n : ℝ) ≤ (n : ℝ) := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hfl : (blockK n : ℝ) ≤ Real.log (n : ℝ) := Nat.floor_le (Real.log_nonneg hn1)
  have h := Real.exp_le_exp.mpr hfl
  rwa [Real.exp_log (by positivity : (0 : ℝ) < (n : ℝ))] at h

private lemma lt_exp_blockK_succ {n : ℕ} (hn : 3 ≤ n) :
    (n : ℝ) < Real.exp ((blockK n : ℝ) + 1) := by
  have hlt : Real.log (n : ℝ) < (blockK n : ℝ) + 1 := Nat.lt_floor_add_one _
  have h := Real.exp_lt_exp.mpr hlt
  rwa [Real.exp_log (by exact_mod_cast (by omega : 0 < n) : (0 : ℝ) < (n : ℝ))] at h

private lemma lt_three_pow_blockK_succ {n : ℕ} (hn : 3 ≤ n) :
    n < 3 ^ (blockK n + 1) := by
  have h1 : (n : ℝ) < Real.exp ((blockK n + 1 : ℕ) : ℝ) := by
    simpa [Nat.cast_add, Nat.cast_one] using lt_exp_blockK_succ hn
  have h2 : Real.exp ((blockK n + 1 : ℕ) : ℝ) = (Real.exp 1) ^ (blockK n + 1) := by
    rw [← Real.exp_nat_mul, mul_one]
  have h3 : (Real.exp 1) ^ (blockK n + 1) < (3 : ℝ) ^ (blockK n + 1) :=
    pow_lt_pow_left₀ exp_one_lt_three (Real.exp_pos 1).le (Nat.succ_ne_zero _)
  have h4 : (n : ℝ) < ((3 ^ (blockK n + 1) : ℕ) : ℝ) := by
    rw [Nat.cast_pow]; push_cast; linarith
  exact_mod_cast h4

private lemma mem_blockMembers_iff (b : BlockId) (p : ℕ) :
    p ∈ blockMembers b ↔ owner p = b := by
  cases b with
  | inl q =>
    dsimp only [blockMembers, owner]
    by_cases hq : q.Prime ∧ 3 ≤ q
    · rw [if_pos hq]
      simp only [Finset.notMem_empty, false_iff]
      intro h
      by_cases hp : p.Prime ∧ 3 ≤ p
      · rw [if_pos hp] at h; exact Sum.inr_ne_inl h
      · rw [if_neg hp] at h; exact hp ((Sum.inl.inj h) ▸ hq)
    · rw [if_neg hq, Finset.mem_singleton]
      constructor
      · intro hpq; subst hpq; rw [if_neg hq]
      · intro h
        by_cases hp : p.Prime ∧ 3 ≤ p
        · rw [if_pos hp] at h; exact False.elim (Sum.inr_ne_inl h)
        · rw [if_neg hp] at h; exact Sum.inl.inj h
  | inr kj =>
    unfold blockMembers owner
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hp1, hp2, hkey⟩
      rw [if_pos ⟨hp1, hp2⟩, hkey]
    · intro h
      by_cases hp : p.Prime ∧ 3 ≤ p
      · rw [if_pos hp] at h
        have hkey : blockKey p = kj := Sum.inr.inj h
        have hk : blockK p = kj.1 := congrArg Prod.fst hkey
        refine ⟨?_, hp.1, hp.2, hkey⟩
        rw [← hk]
        exact lt_three_pow_blockK_succ hp.2
      · rw [if_neg hp] at h; exact False.elim (Sum.inl_ne_inr h)

private lemma mem_blockMembers_owner (p : ℕ) : p ∈ blockMembers (owner p) :=
  (mem_blockMembers_iff (owner p) p).mpr rfl

private lemma blockJ_lt {n : ℕ} (hn : 3 ≤ n) : blockJ n < (blockK n) ^ 3 := by
  unfold blockJ
  have hk1 : 1 ≤ blockK n := blockK_ge_one hn
  have hkpos : (0 : ℝ) < (blockK n : ℝ) ^ 3 := by
    have : (0 : ℝ) < (blockK n : ℝ) := by exact_mod_cast (by omega : 0 < blockK n)
    positivity
  have hlt : Real.log (n : ℝ) - (blockK n : ℝ) < 1 := by
    unfold blockK; linarith [Nat.lt_floor_add_one (Real.log (n : ℝ))]
  have hprod : (Real.log (n : ℝ) - (blockK n : ℝ)) * (blockK n : ℝ) ^ 3 < ((blockK n ^ 3 : ℕ) : ℝ) := by
    rw [Nat.cast_pow]; nlinarith
  exact (Nat.floor_lt (by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hfl : (blockK n : ℝ) ≤ Real.log (n : ℝ) := Nat.floor_le (Real.log_nonneg hn1)
    exact mul_nonneg (sub_nonneg.mpr hfl) hkpos.le)).mpr hprod

private lemma anchor_bounds {n : ℕ} (hn : 3 ≤ n) :
    anchor (blockK n) (blockJ n) ≤ Real.log (n : ℝ) ∧
    Real.log (n : ℝ) < anchor (blockK n) (blockJ n) + 1 / ((blockK n : ℝ) ^ 3) ∧
    0 ≤ anchor (blockK n) (blockJ n) ∧
    anchor (blockK n) (blockJ n) ≤ (blockK n : ℝ) + 1 := by
  have hk1 : 1 ≤ blockK n := blockK_ge_one hn
  have hkpos : (0 : ℝ) < (blockK n : ℝ) := by exact_mod_cast (by omega : 0 < blockK n)
  have hk3 : (0 : ℝ) < (blockK n : ℝ) ^ 3 := by positivity
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hfl : (blockK n : ℝ) ≤ Real.log (n : ℝ) := Nat.floor_le (Real.log_nonneg hn1)
  have hlo : (blockJ n : ℝ) ≤ (Real.log (n : ℝ) - (blockK n : ℝ)) * (blockK n : ℝ) ^ 3 :=
    Nat.floor_le (mul_nonneg (sub_nonneg.mpr hfl) hk3.le)
  have hhi : (Real.log (n : ℝ) - (blockK n : ℝ)) * (blockK n : ℝ) ^ 3 < (blockJ n : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hjlt : (blockJ n : ℝ) < (blockK n : ℝ) ^ 3 := by
    have := blockJ_lt hn
    exact_mod_cast this
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold anchor
    have hdiv : (blockJ n : ℝ) / (blockK n : ℝ) ^ 3 ≤ Real.log (n : ℝ) - (blockK n : ℝ) :=
      (div_le_iff₀ hk3).mpr hlo
    linarith
  · unfold anchor
    have hdiv : Real.log (n : ℝ) - (blockK n : ℝ) < ((blockJ n : ℝ) + 1) / (blockK n : ℝ) ^ 3 :=
      (lt_div_iff₀ hk3).mpr hhi
    rw [add_div] at hdiv; linarith
  · unfold anchor; positivity
  · unfold anchor
    have hdiv : (blockJ n : ℝ) / (blockK n : ℝ) ^ 3 ≤ 1 := (div_le_one hk3).mpr hjlt.le
    linarith

private def keyLt (a b : ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

private instance : DecidableRel keyLt := fun a b => by
  unfold keyLt; infer_instance

private lemma blockKey_mono_le {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n) :
    blockK m ≤ blockK n ∧ (blockK m = blockK n → blockJ m ≤ blockJ n) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hlog : Real.log (m : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log hm0 (by exact_mod_cast hmn)
  have hK : blockK m ≤ blockK n := Nat.floor_mono hlog
  refine ⟨hK, fun heq => ?_⟩
  unfold blockJ
  rw [heq]
  apply Nat.floor_mono
  have hk3 : (0 : ℝ) ≤ (blockK n : ℝ) ^ 3 := by positivity
  nlinarith

private lemma keyLt_of_le_ne {m n : ℕ} (hm : 3 ≤ m) (hmn : m ≤ n)
    (hne : blockKey m ≠ blockKey n) : keyLt (blockKey m) (blockKey n) := by
  have ⟨hK, hJ⟩ := blockKey_mono_le hm hmn
  rcases lt_or_eq_of_le hK with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, lt_of_le_of_ne (hJ heq) ?_⟩
    intro hjeq
    exact hne (Prod.ext heq hjeq)

private lemma lt_of_keyLt {m n : ℕ} (_hm : 3 ≤ m) (hn : 3 ≤ n)
    (hlt : keyLt (blockKey m) (blockKey n)) : m < n := by
  by_contra hge
  have hnm : n ≤ m := Nat.le_of_not_lt hge
  have ⟨hK, hJ⟩ := blockKey_mono_le hn hnm
  rcases hlt with h1 | ⟨h1, h2⟩
  · exact not_lt_of_ge hK h1
  · exact not_lt_of_ge (hJ h1.symm) h2

private lemma blockKey_ne_of_keyLt {a b : ℕ × ℕ} (h : keyLt a b) : a ≠ b := by
  intro heq; subst heq
  rcases h with h1 | ⟨_, h2⟩ <;> exact lt_irrefl _ (by assumption)

private noncomputable def isCoupledBlock (b : BlockId) : Bool :=
  match b with
  | Sum.inl _ => false
  | Sum.inr _ => decide (blockMembers b).Nonempty

private noncomputable def blockVar (b : BlockId) : ℝ :=
  ∑ p : Elem b, (1 : ℝ) / (p.1 : ℝ)

private noncomputable def blockWt (b : BlockId) (p : Elem b) : ℝ :=
  (1 / Real.sqrt (p.1 : ℝ)) / Real.sqrt (blockVar b)

private lemma block_elem_prime_ge_three {k j : ℕ} (p : Elem (Sum.inr (k, j))) :
    p.1.Prime ∧ 3 ≤ p.1 ∧ blockKey p.1 = (k, j) := by
  have hp := p.2
  unfold blockMembers at hp
  simp only [Finset.mem_filter, Finset.mem_range] at hp
  exact hp.2

private lemma blockVar_pos_of_coupled {b : BlockId} (hb : isCoupledBlock b = true) :
    0 < blockVar b := by
  cases b with
  | inl _ => simp [isCoupledBlock] at hb
  | inr kj =>
    simp only [isCoupledBlock, decide_eq_true_eq] at hb
    obtain ⟨p0, hp0⟩ := hb
    unfold blockVar
    have hpos : (0 : ℝ) < (1 : ℝ) / (p0 : ℝ) := by
      have hp3 : 3 ≤ p0 := (block_elem_prime_ge_three ⟨p0, hp0⟩).2.1
      have : (0 : ℝ) < (p0 : ℝ) := by exact_mod_cast (by omega : 0 < p0)
      positivity
    have hle : (1 : ℝ) / (p0 : ℝ) ≤ ∑ p : Elem (Sum.inr kj), (1 : ℝ) / (p.1 : ℝ) :=
      Finset.single_le_sum (f := fun p : Elem (Sum.inr kj) => (1 : ℝ) / (p.1 : ℝ))
        (fun p _ => by positivity) (Finset.mem_univ (⟨p0, hp0⟩ : Elem (Sum.inr kj)))
    linarith

private lemma blockWt_nonneg (b : BlockId) (p : Elem b) : 0 ≤ blockWt b p := by
  unfold blockWt; positivity

private lemma sum_blockWt_sq {b : BlockId} (hb : isCoupledBlock b = true) :
    ∑ p : Elem b, (blockWt b p) ^ 2 = 1 := by
  have hv : 0 < blockVar b := blockVar_pos_of_coupled hb
  have hterm : ∀ p : Elem b, (blockWt b p) ^ 2 = ((1 : ℝ) / (p.1 : ℝ)) / blockVar b := fun p => by
    unfold blockWt
    rw [div_pow, one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hv.le, one_div]
  simp_rw [hterm, ← Finset.sum_div]
  change blockVar b / blockVar b = 1
  exact div_self hv.ne'

private noncomputable def angleOfUnit (e : ℝ × ℝ) : ℝ :=
  if 0 ≤ e.2 then Real.arccos e.1 else -Real.arccos e.1

private lemma measurable_angleOfUnit : Measurable angleOfUnit := by
  unfold angleOfUnit
  exact Measurable.ite (measurableSet_le measurable_const measurable_snd)
    (Real.continuous_arccos.measurable.comp measurable_fst)
    (Real.continuous_arccos.measurable.comp measurable_fst).neg

private lemma cos_sin_angleOfUnit {e : ℝ × ℝ} (he : e.1 ^ 2 + e.2 ^ 2 = 1) :
    Real.cos (angleOfUnit e) = e.1 ∧ Real.sin (angleOfUnit e) = e.2 := by
  have hx : -1 ≤ e.1 ∧ e.1 ≤ 1 := by
    have hsq : e.1 ^ 2 ≤ 1 := by nlinarith [sq_nonneg e.2]
    exact ⟨by nlinarith, by nlinarith⟩
  have h1x : 1 - e.1 ^ 2 = e.2 ^ 2 := by linarith
  unfold angleOfUnit
  by_cases hy : 0 ≤ e.2
  · rw [if_pos hy, Real.cos_arccos hx.1 hx.2, Real.sin_arccos, h1x, Real.sqrt_sq hy]
    exact ⟨rfl, rfl⟩
  · push Not at hy
    rw [if_neg (not_le.mpr hy), Real.cos_neg, Real.cos_arccos hx.1 hx.2,
      Real.sin_neg, Real.sin_arccos, h1x, Real.sqrt_sq_eq_abs, abs_of_neg hy, neg_neg]
    exact ⟨rfl, rfl⟩

private noncomputable def rot2 (α : ℝ) (e : ℝ × ℝ) : ℝ × ℝ :=
  (e.1 * Real.cos α - e.2 * Real.sin α, e.1 * Real.sin α + e.2 * Real.cos α)

private lemma rot2_eq_cos_sin {e : ℝ × ℝ} (he : e.1 ^ 2 + e.2 ^ 2 = 1) (α : ℝ) :
    rot2 α e = (Real.cos (α + angleOfUnit e), Real.sin (α + angleOfUnit e)) := by
  obtain ⟨hc, hs⟩ := cos_sin_angleOfUnit he
  unfold rot2
  ext
  · rw [Real.cos_add, hc, hs]; ring
  · rw [Real.sin_add, hc, hs]; ring

private lemma rot2_norm_sq {e : ℝ × ℝ} (he : e.1 ^ 2 + e.2 ^ 2 = 1) (α : ℝ) :
    (rot2 α e).1 ^ 2 + (rot2 α e).2 ^ 2 = 1 := by
  rw [rot2_eq_cos_sin he α]
  exact Real.cos_sq_add_sin_sq _

-- Per-block probability space: (((th, u), α), z) so every marginal is a direct projection!
private abbrev BlockSpace (b : BlockId) : Type :=
  (((Elem b → ℝ) × ℝ) × ℝ) × (Bool × Elem b → ℝ)

private noncomputable def blockMeasure (b : BlockId) : Measure (BlockSpace b) :=
  (((Measure.pi fun _ : Elem b => unif2pi).prod unif01).prod unif2pi).prod
    (Measure.pi fun _ : Bool × Elem b => gaussianReal 0 1)

private instance instIsProbBlockMeasure (b : BlockId) :
    IsProbabilityMeasure (blockMeasure b) := by
  unfold blockMeasure
  infer_instance

private noncomputable def walkVec (b : BlockId) (th : Elem b → ℝ) : ℝ × ℝ :=
  (∑ p : Elem b, blockWt b p * Real.cos (th p), ∑ p : Elem b, blockWt b p * Real.sin (th p))

private noncomputable def walkRad (b : BlockId) (th : Elem b → ℝ) : ℝ :=
  Real.sqrt ((walkVec b th).1 ^ 2 + (walkVec b th).2 ^ 2)

private noncomputable def walkDir (b : BlockId) (th : Elem b → ℝ) : ℝ × ℝ :=
  if 0 < walkRad b th then ((walkVec b th).1 / walkRad b th, (walkVec b th).2 / walkRad b th)
  else (1, 0)

private lemma measurable_walkVec (b : BlockId) : Measurable (walkVec b) := by
  unfold walkVec; fun_prop

private lemma measurable_walkRad (b : BlockId) : Measurable (walkRad b) := by
  unfold walkRad
  exact (((measurable_fst.comp (measurable_walkVec b)).pow_const 2).add
    ((measurable_snd.comp (measurable_walkVec b)).pow_const 2)).sqrt

private lemma measurable_walkDir (b : BlockId) : Measurable (walkDir b) := by
  unfold walkDir
  exact Measurable.ite (measurableSet_lt measurable_const (measurable_walkRad b))
    (((measurable_fst.comp (measurable_walkVec b)).div (measurable_walkRad b)).prodMk
      ((measurable_snd.comp (measurable_walkVec b)).div (measurable_walkRad b)))
    measurable_const

private lemma walkDir_norm_sq (b : BlockId) (th : Elem b → ℝ) :
    (walkDir b th).1 ^ 2 + (walkDir b th).2 ^ 2 = 1 := by
  unfold walkDir
  by_cases h : 0 < walkRad b th
  · rw [if_pos h]
    dsimp only
    rw [div_pow, div_pow, ← add_div]
    have hsq : (walkVec b th).1 ^ 2 + (walkVec b th).2 ^ 2 = walkRad b th ^ 2 :=
      (Real.sq_sqrt (by positivity)).symm
    rw [hsq, div_self (pow_pos h 2).ne']
  · rw [if_neg h]; norm_num

private lemma walkRad_mul_walkDir (b : BlockId) (th : Elem b → ℝ) :
    walkRad b th * (walkDir b th).1 = (walkVec b th).1 ∧
    walkRad b th * (walkDir b th).2 = (walkVec b th).2 := by
  unfold walkDir
  by_cases h : 0 < walkRad b th
  · rw [if_pos h]; dsimp only
    exact ⟨mul_div_cancel₀ _ h.ne', mul_div_cancel₀ _ h.ne'⟩
  · rw [if_neg h]; dsimp only
    have h0 : walkRad b th = 0 := le_antisymm (not_lt.mp h) (Real.sqrt_nonneg _)
    have hsum0 : (walkVec b th).1 ^ 2 + (walkVec b th).2 ^ 2 = 0 := by
      have hsq : walkRad b th ^ 2 = (walkVec b th).1 ^ 2 + (walkVec b th).2 ^ 2 :=
        Real.sq_sqrt (by positivity)
      rw [h0] at hsq; linarith
    have hv1 : (walkVec b th).1 = 0 := by nlinarith [sq_nonneg (walkVec b th).1, sq_nonneg (walkVec b th).2]
    have hv2 : (walkVec b th).2 = 0 := by nlinarith [sq_nonneg (walkVec b th).1, sq_nonneg (walkVec b th).2]
    rw [h0, hv1, hv2]; simp

private noncomputable def thetaLocal (b : BlockId) (p : Elem b) (ω : BlockSpace b) : ℝ :=
  wrap2pi (ω.1.1.1 p + ω.1.2)

private lemma measurable_thetaLocal (b : BlockId) (p : Elem b) : Measurable (thetaLocal b p) := by
  unfold thetaLocal
  exact measurable_wrap2pi.comp (((measurable_pi_apply p).comp
    (measurable_fst.comp (measurable_fst.comp measurable_fst))).add
    (measurable_snd.comp measurable_fst))

private lemma thetaLocal_joint_law (b : BlockId) :
    (blockMeasure b).map (fun ω p => thetaLocal b p ω) =
      Measure.pi fun _ : Elem b => unif2pi := by
  let Pθ : Measure (Elem b → ℝ) := Measure.pi fun _ : Elem b => unif2pi
  let proj : BlockSpace b → (Elem b → ℝ) × ℝ := fun ω => (ω.1.1.1, ω.1.2)
  have hproj_mp : MeasurePreserving proj (blockMeasure b) (Pθ.prod unif2pi) :=
    (measurePreserving_fst.prod (MeasurePreserving.id unif2pi)).comp measurePreserving_fst
  let shift : (Elem b → ℝ) × ℝ → (Elem b → ℝ) := fun x p => wrap2pi (x.1 p + x.2)
  have hshift_m : Measurable shift :=
    measurable_pi_lambda _ fun p =>
      measurable_wrap2pi.comp (((measurable_pi_apply p).comp measurable_fst).add measurable_snd)
  have hcomp : (fun ω p => thetaLocal b p ω) = shift ∘ proj := rfl
  rw [hcomp, ← Measure.map_map hshift_m hproj_mp.measurable, hproj_mp.map_eq]
  ext s hs
  rw [Measure.map_apply hshift_m hs, Measure.prod_apply_symm (hshift_m hs)]
  have hinner : ∀ α : ℝ, Pθ ((fun th => (th, α)) ⁻¹' (shift ⁻¹' s)) = Pθ s := fun α => by
    have hpre : (fun th => (th, α)) ⁻¹' (shift ⁻¹' s) =
        (fun th p => wrap2pi (th p + α)) ⁻¹' s := rfl
    have hm : Measurable (fun th : Elem b → ℝ => fun p => wrap2pi (th p + α)) :=
      measurable_pi_lambda _ fun p =>
        measurable_wrap2pi.comp ((measurable_pi_apply p).add measurable_const)
    rw [hpre, ← Measure.map_apply hm hs]
    have hpi := Measure.pi_map_pi (μ := fun _ : Elem b => unif2pi)
      (f := fun (_ : Elem b) x => wrap2pi (x + α))
      (fun _ => (measurable_wrap2pi.comp (measurable_id.add measurable_const)).aemeasurable)
    have hrot : unif2pi.map (fun x => wrap2pi (x + α)) = unif2pi :=
      (measurePreserving_wrap2pi_add α).map_eq
    simp only [hrot] at hpi
    exact congrArg (fun m => m s) hpi
  simp_rw [hinner]
  rw [lintegral_const, measure_univ, mul_one]

private noncomputable def VLocal (b : BlockId) (p : (Elem b → ℝ) × ℝ) : ℝ :=
  randQuantile (Measure.pi fun _ : Elem b => unif2pi) (walkRad b) p

private noncomputable def SLocal (b : BlockId) (p : (Elem b → ℝ) × ℝ) : ℝ :=
  Real.sqrt (-Real.log (1 - VLocal b p))

private noncomputable def YLocalCore (b : BlockId) (q : ((Elem b → ℝ) × ℝ) × ℝ) : ℝ × ℝ :=
  (SLocal b q.1 * (rot2 q.2 (walkDir b q.1.1)).1,
   SLocal b q.1 * (rot2 q.2 (walkDir b q.1.1)).2)

private noncomputable def YLocal (b : BlockId) (ω : BlockSpace b) : ℝ × ℝ :=
  YLocalCore b ω.1

private lemma measurable_VLocal (b : BlockId) : Measurable (VLocal b) :=
  measurable_randQuantile _ _ (measurable_walkRad b)

private lemma measurable_SLocal (b : BlockId) : Measurable (SLocal b) := by
  unfold SLocal
  exact ((measurable_const.sub (measurable_VLocal b)).log.neg).sqrt

private lemma measurable_YLocalCore (b : BlockId) : Measurable (YLocalCore b) := by
  unfold YLocalCore rot2
  have hS : Measurable (fun q : ((Elem b → ℝ) × ℝ) × ℝ => SLocal b q.1) :=
    (measurable_SLocal b).comp measurable_fst
  have hd1 : Measurable (fun q : ((Elem b → ℝ) × ℝ) × ℝ => (walkDir b q.1.1).1) :=
    measurable_fst.comp ((measurable_walkDir b).comp (measurable_fst.comp measurable_fst))
  have hd2 : Measurable (fun q : ((Elem b → ℝ) × ℝ) × ℝ => (walkDir b q.1.1).2) :=
    measurable_snd.comp ((measurable_walkDir b).comp (measurable_fst.comp measurable_fst))
  have hc : Measurable (fun q : ((Elem b → ℝ) × ℝ) × ℝ => Real.cos q.2) :=
    Real.continuous_cos.measurable.comp measurable_snd
  have hs : Measurable (fun q : ((Elem b → ℝ) × ℝ) × ℝ => Real.sin q.2) :=
    Real.continuous_sin.measurable.comp measurable_snd
  exact (hS.mul ((hd1.mul hc).sub (hd2.mul hs))).prodMk
    (hS.mul ((hd1.mul hs).add (hd2.mul hc)))

private lemma YLocalCore_eq_boxMuller (b : BlockId) (q : ((Elem b → ℝ) × ℝ) × ℝ) :
    YLocalCore b q =
      boxMuller (VLocal b q.1) (wrap2pi (q.2 + angleOfUnit (walkDir b q.1.1))) := by
  unfold YLocalCore boxMuller SLocal
  rw [rot2_eq_cos_sin (walkDir_norm_sq b q.1.1) q.2, cos_wrap2pi, sin_wrap2pi]

private lemma YLocalCore_law (b : BlockId) :
    (((Measure.pi fun _ : Elem b => unif2pi).prod unif01).prod unif2pi).map (YLocalCore b) =
      (gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0)) := by
  let Pθ : Measure (Elem b → ℝ) := Measure.pi fun _ : Elem b => unif2pi
  let P1 : Measure ((Elem b → ℝ) × ℝ) := Pθ.prod unif01
  let F : ((Elem b → ℝ) × ℝ) × ℝ → ℝ × ℝ :=
    fun q => (VLocal b q.1, wrap2pi (q.2 + angleOfUnit (walkDir b q.1.1)))
  have hF_m : Measurable F :=
    ((measurable_VLocal b).comp measurable_fst).prodMk
      (measurable_wrap2pi.comp (measurable_snd.add
        (measurable_angleOfUnit.comp ((measurable_walkDir b).comp (measurable_fst.comp measurable_fst)))))
  have hF_law : (P1.prod unif2pi).map F = unif01.prod unif2pi := by
    ext s hs
    rw [Measure.map_apply hF_m hs, Measure.prod_apply (hF_m hs), Measure.prod_apply hs]
    have hinner : ∀ p : (Elem b → ℝ) × ℝ,
        unif2pi (Prod.mk p ⁻¹' (F ⁻¹' s)) = unif2pi (Prod.mk (VLocal b p) ⁻¹' s) := fun p => by
      let φ := angleOfUnit (walkDir b p.1)
      have hpre : Prod.mk p ⁻¹' (F ⁻¹' s) =
          (fun α => wrap2pi (α + φ)) ⁻¹' (Prod.mk (VLocal b p) ⁻¹' s) := rfl
      have hwf : Measurable (fun α : ℝ => wrap2pi (α + φ)) :=
        measurable_wrap2pi.comp (measurable_id.add measurable_const)
      rw [hpre, ← Measure.map_apply hwf (measurable_prodMk_left hs),
        (measurePreserving_wrap2pi_add φ).map_eq]
    simp_rw [hinner]
    have hV_law : P1.map (VLocal b) = unif01 :=
      randomized_cdf_uniform Pθ (walkRad b) (measurable_walkRad b)
    rw [← hV_law, lintegral_map (measurable_measure_prodMk_left hs) (measurable_VLocal b)]
  have hcomp : YLocalCore b = (fun p : ℝ × ℝ => boxMuller p.1 p.2) ∘ F := by
    funext q; exact YLocalCore_eq_boxMuller b q
  rw [hcomp, ← Measure.map_map measurable_boxMuller hF_m, hF_law, box_muller_law]

private noncomputable def gLocal (b : BlockId) (sp : Bool × Elem b) (ω : BlockSpace b) : ℝ :=
  if isCoupledBlock b then
    let s := sp.1
    let p := sp.2
    ω.2 (s, p) - blockWt b p * (∑ q : Elem b, blockWt b q * ω.2 (s, q)) +
      blockWt b p * Real.sqrt 2 * (if s then (YLocal b ω).2 else (YLocal b ω).1)
  else ω.2 sp

private lemma measurable_gLocal (b : BlockId) (sp : Bool × Elem b) :
    Measurable (gLocal b sp) := by
  unfold gLocal
  split_ifs
  · have hY : Measurable (YLocal b) := (measurable_YLocalCore b).comp measurable_fst
    have h1 : Measurable (fun ω : BlockSpace b => ω.2 (sp.1, sp.2)) :=
      (measurable_pi_apply _).comp measurable_snd
    have h2 : Measurable (fun ω : BlockSpace b => ∑ q : Elem b, blockWt b q * ω.2 (sp.1, q)) :=
      Finset.measurable_sum _ fun q _ => measurable_const.mul ((measurable_pi_apply _).comp measurable_snd)
    have h3 : Measurable (fun ω : BlockSpace b => if sp.1 then (YLocal b ω).2 else (YLocal b ω).1) := by
      cases sp.1 <;> [exact measurable_fst.comp hY; exact measurable_snd.comp hY]
    exact (h1.sub (measurable_const.mul h2)).add (measurable_const.mul h3)
  · exact (measurable_pi_apply sp).comp measurable_snd

private lemma gLocal_sum_eq {b : BlockId} (hb : isCoupledBlock b = true) (s : Bool) (ω : BlockSpace b) :
    ∑ p : Elem b, gLocal b (s, p) ω / Real.sqrt (2 * (p.1 : ℝ)) =
      Real.sqrt (blockVar b) * (if s then (YLocal b ω).2 else (YLocal b ω).1) := by
  have hv : 0 < blockVar b := blockVar_pos_of_coupled hb
  have hsum_c : ∑ p : Elem b, (blockWt b p) ^ 2 = 1 := sum_blockWt_sq hb
  have hcoeff : ∀ p : Elem b,
      (1 : ℝ) / Real.sqrt (2 * (p.1 : ℝ)) = blockWt b p * (Real.sqrt (blockVar b) / Real.sqrt 2) := fun p => by
    unfold blockWt
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hsv : Real.sqrt (blockVar b) ≠ 0 := (Real.sqrt_pos.mpr hv).ne'
    field_simp
  have hterm : ∀ p : Elem b,
      gLocal b (s, p) ω / Real.sqrt (2 * (p.1 : ℝ)) =
        (Real.sqrt (blockVar b) / Real.sqrt 2) *
          (blockWt b p * ω.2 (s, p) -
            (blockWt b p) ^ 2 * (∑ q : Elem b, blockWt b q * ω.2 (s, q)) +
            (blockWt b p) ^ 2 * Real.sqrt 2 * (if s then (YLocal b ω).2 else (YLocal b ω).1)) := fun p => by
    rw [div_eq_mul_one_div, hcoeff p]
    unfold gLocal; rw [if_pos hb]; dsimp only
    ring
  simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, hsum_c, one_mul, sub_self, zero_add]
  have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp

private lemma gLocal_joint_law (b : BlockId) :
    (blockMeasure b).map (fun ω sp => gLocal b sp ω) =
      Measure.pi fun _ : Bool × Elem b => gaussianReal 0 1 := by
  by_cases hb : isCoupledBlock b = true
  · have hsum_c : ∑ p : Elem b, (blockWt b p) ^ 2 = 1 := sum_blockWt_sq hb
    have hmeas_g : Measurable (fun ω : BlockSpace b => fun sp => gLocal b sp ω) :=
      measurable_pi_lambda _ fun sp => measurable_gLocal b sp
    have hprob_g : IsProbabilityMeasure ((blockMeasure b).map (fun ω sp => gLocal b sp ω)) :=
      Measure.isProbabilityMeasure_map hmeas_g.aemeasurable
    refine (charFun_eq_pi_iff (μ := fun _ : Bool × Elem b => gaussianReal 0 1)
      (ν := (blockMeasure b).map (fun ω sp => gLocal b sp ω))).mp fun t => ?_
    let P1 : Measure (((Elem b → ℝ) × ℝ) × ℝ) :=
      ((Measure.pi fun _ : Elem b => unif2pi).prod unif01).prod unif2pi
    let Pz : Measure (Bool × Elem b → ℝ) := Measure.pi fun _ : Bool × Elem b => gaussianReal 0 1
    let τ : Bool → ℝ := fun s => ∑ p : Elem b, blockWt b p * t.ofLp (s, p)
    let t' : Bool × Elem b → ℝ := fun sp => t.ofLp sp - blockWt b sp.2 * τ sp.1
    have hm_lp : Measurable (WithLp.toLp 2 : (Bool × Elem b → ℝ) → WithLp 2 (Bool × Elem b → ℝ)) :=
      (MeasurableEquiv.toLp 2 (Bool × Elem b → ℝ)).measurable
    rw [Measure.map_map hm_lp hmeas_g, charFun_apply,
      integral_map (hm_lp.comp hmeas_g).aemeasurable (by fun_prop)]
    simp only [Function.comp_apply]
    have hinner : ∀ ω : BlockSpace b,
        ⟪WithLp.toLp 2 (fun sp => gLocal b sp ω), t⟫ =
          (Real.sqrt 2 * τ false * (YLocal b ω).1 + Real.sqrt 2 * τ true * (YLocal b ω).2) +
          (∑ sp : Bool × Elem b, t' sp * ω.2 sp) := fun ω => by
      rw [PiLp.inner_apply]
      have h1 : ∀ sp : Bool × Elem b,
          ⟪(WithLp.toLp 2 (fun sp => gLocal b sp ω)) sp, t sp⟫ = t.ofLp sp * gLocal b sp ω := fun sp => by
        simp only [RCLike.inner_apply, conj_trivial]
      simp_rw [h1]
      rw [Fintype.sum_prod_type]
      have hpart : ∀ s : Bool,
          ∑ p : Elem b, t.ofLp (s, p) * gLocal b (s, p) ω =
            (∑ p : Elem b, t' (s, p) * ω.2 (s, p)) +
            Real.sqrt 2 * τ s * (if s then (YLocal b ω).2 else (YLocal b ω).1) := fun s => by
        have hexp : ∀ p : Elem b, t.ofLp (s, p) * gLocal b (s, p) ω =
            t.ofLp (s, p) * ω.2 (s, p) -
            (blockWt b p * t.ofLp (s, p)) * (∑ q : Elem b, blockWt b q * ω.2 (s, q)) +
            (blockWt b p * t.ofLp (s, p)) * (Real.sqrt 2 * (if s then (YLocal b ω).2 else (YLocal b ω).1)) := fun p => by
          unfold gLocal; rw [if_pos hb]; dsimp only; ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul]
        have hLHS_z : ∑ p : Elem b, t' (s, p) * ω.2 (s, p) =
            ∑ p : Elem b, t.ofLp (s, p) * ω.2 (s, p) -
            (∑ p : Elem b, blockWt b p * t.ofLp (s, p)) * (∑ q : Elem b, blockWt b q * ω.2 (s, q)) := by
          have : ∀ p : Elem b, t' (s, p) * ω.2 (s, p) =
              t.ofLp (s, p) * ω.2 (s, p) - τ s * (blockWt b p * ω.2 (s, p)) := fun p => by
            dsimp [t']; ring
          simp_rw [this, Finset.sum_sub_distrib, ← Finset.mul_sum]; dsimp [τ]
        rw [hLHS_z]; dsimp [τ]; ring
      rw [Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_bool, hpart true, hpart false,
        if_pos rfl, if_neg Bool.false_ne_true]
      ring
    have hsplit : ∀ ω : BlockSpace b,
        Complex.exp (((⟪WithLp.toLp 2 (fun sp => gLocal b sp ω), t⟫ : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((Real.sqrt 2 * τ false * (YLocalCore b ω.1).1 +
            Real.sqrt 2 * τ true * (YLocalCore b ω.1).2 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((∑ sp : Bool × Elem b, t' sp * ω.2 sp : ℝ) : ℂ) * Complex.I) := fun ω => by
      rw [hinner ω, Complex.ofReal_add, add_mul, Complex.exp_add]; rfl
    simp_rw [hsplit]
    change ∫ ω : (((Elem b → ℝ) × ℝ) × ℝ) × (Bool × Elem b → ℝ),
        Complex.exp (((Real.sqrt 2 * τ false * (YLocalCore b ω.1).1 +
          Real.sqrt 2 * τ true * (YLocalCore b ω.1).2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((∑ sp : Bool × Elem b, t' sp * ω.2 sp : ℝ) : ℂ) * Complex.I) ∂(P1.prod Pz) = _
    have hY_cf : ∫ q, Complex.exp (((Real.sqrt 2 * τ false * (YLocalCore b q).1 +
          Real.sqrt 2 * τ true * (YLocalCore b q).2 : ℝ) : ℂ) * Complex.I) ∂P1 =
        Complex.exp (-(((τ false ^ 2 + τ true ^ 2 : ℝ) : ℂ)) / 2) := by
      have hmpY : MeasurePreserving (YLocalCore b) P1
          ((gaussianReal 0 (1 / 2 : ℝ≥0)).prod (gaussianReal 0 (1 / 2 : ℝ≥0))) :=
        ⟨measurable_YLocalCore b, YLocalCore_law b⟩
      rw [← integral_map
        (f := fun x : ℝ × ℝ => Complex.exp (((Real.sqrt 2 * τ false * x.1 +
          Real.sqrt 2 * τ true * x.2 : ℝ) : ℂ) * Complex.I))
        hmpY.measurable.aemeasurable (by fun_prop), hmpY.map_eq]
      simp_rw [Complex.ofReal_add, add_mul, Complex.exp_add]
      rw [integral_prod_mul
        (f := fun x : ℝ => Complex.exp ((Real.sqrt 2 * τ false * x : ℝ) * Complex.I))
        (g := fun y : ℝ => Complex.exp ((Real.sqrt 2 * τ true * y : ℝ) * Complex.I))]
      have hcf_half : ∀ s : ℝ, ∫ x : ℝ, Complex.exp ((s * x : ℝ) * Complex.I) ∂(gaussianReal 0 (1 / 2 : ℝ≥0)) =
          Complex.exp (-((s ^ 2 : ℝ) : ℂ) / 4) := fun s => by
        have h := charFun_gaussianReal (μ := 0) (v := (1 / 2 : ℝ≥0)) s
        rw [charFun_apply_real] at h
        have heq : (fun x : ℝ => Complex.exp ((s * x : ℝ) * Complex.I)) =
            fun x : ℝ => Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I) := by ext x; push_cast; ring_nf
        rw [heq, h]; push_cast; congr 1; ring
      rw [hcf_half, hcf_half, ← Complex.exp_add]
      congr 1
      have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hr : -((Real.sqrt 2 * τ false) ^ 2) / 4 + -((Real.sqrt 2 * τ true) ^ 2) / 4 =
          -(τ false ^ 2 + τ true ^ 2) / 2 := by
        rw [mul_pow, mul_pow, hsq2]; ring
      exact_mod_cast hr
    have hZ_cf : ∫ z, Complex.exp (((∑ sp : Bool × Elem b, t' sp * z sp : ℝ) : ℂ) * Complex.I) ∂Pz =
        Complex.exp (-((∑ sp : Bool × Elem b, (t' sp) ^ 2 : ℝ) : ℂ) / 2) := by
      simp_rw [Complex.ofReal_sum, Finset.sum_mul, Complex.exp_sum]
      rw [integral_fintype_prod_eq_prod (fun (sp : Bool × Elem b) (x : ℝ) =>
        Complex.exp (((t' sp * x : ℝ) : ℂ) * Complex.I))]
      have hcf1 : ∀ s : ℝ, ∫ x : ℝ, Complex.exp (((s * x : ℝ) : ℂ) * Complex.I) ∂(gaussianReal 0 1) =
          Complex.exp (-((s ^ 2 : ℝ) : ℂ) / 2) := fun s => by
        have h := charFun_gaussianReal (μ := 0) (v := (1 : ℝ≥0)) s
        rw [charFun_apply_real] at h
        have heq : (fun x : ℝ => Complex.exp (((s * x : ℝ) : ℂ) * Complex.I)) =
            fun x : ℝ => Complex.exp ((s : ℂ) * (x : ℂ) * Complex.I) := by ext x; push_cast; ring_nf
        rw [heq, h]; push_cast; congr 1; ring
      simp_rw [hcf1, ← Complex.exp_sum]
      congr 1
      rw [← Finset.sum_div, Finset.sum_neg_distrib, ← Complex.ofReal_sum]
    have hpyth : (∑ sp : Bool × Elem b, (t' sp) ^ 2) + (τ false ^ 2 + τ true ^ 2) =
        ∑ sp : Bool × Elem b, (t.ofLp sp) ^ 2 := by
      have hs : ∀ s : Bool, (∑ p : Elem b, (t' (s, p)) ^ 2) + τ s ^ 2 =
          ∑ p : Elem b, (t.ofLp (s, p)) ^ 2 := fun s => by
        have hexp : ∀ p : Elem b, (t' (s, p)) ^ 2 =
            (t.ofLp (s, p)) ^ 2 - 2 * τ s * (blockWt b p * t.ofLp (s, p)) +
              (blockWt b p) ^ 2 * τ s ^ 2 := fun p => by dsimp [t']; ring
        simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          ← Finset.mul_sum, ← Finset.sum_mul, hsum_c, one_mul]
        dsimp [τ]; ring
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_prod_type, Fintype.sum_bool]
      linarith [hs true, hs false]
    rw [integral_prod_mul (μ := P1) (ν := Pz)
      (f := fun q : ((Elem b → ℝ) × ℝ) × ℝ => Complex.exp (((Real.sqrt 2 * τ false * (YLocalCore b q).1 +
          Real.sqrt 2 * τ true * (YLocalCore b q).2 : ℝ) : ℂ) * Complex.I))
      (g := fun z : Bool × Elem b → ℝ => Complex.exp (((∑ sp : Bool × Elem b, t' sp * z sp : ℝ) : ℂ) * Complex.I)),
      hY_cf, hZ_cf, ← Complex.exp_add]
    have hRHS : ∏ sp : Bool × Elem b, charFun (gaussianReal 0 1) (t sp) =
        Complex.exp (-((∑ sp : Bool × Elem b, (t.ofLp sp) ^ 2 : ℝ) : ℂ) / 2) := by
      have h1 : ∀ sp : Bool × Elem b, charFun (gaussianReal 0 1) (t sp) =
          Complex.exp (-(((t.ofLp sp) ^ 2 : ℝ) : ℂ) / 2) := fun sp => by
        rw [charFun_gaussianReal]; push_cast; congr 1; ring
      simp_rw [h1, ← Complex.exp_sum]
      congr 1
      rw [← Finset.sum_div, Finset.sum_neg_distrib, ← Complex.ofReal_sum]
    rw [hRHS]
    congr 1
    have hc : (-(((τ false ^ 2 + τ true ^ 2 : ℝ) : ℂ)) / 2) +
        (-((∑ sp : Bool × Elem b, (t' sp) ^ 2 : ℝ) : ℂ) / 2) =
        -(((∑ sp : Bool × Elem b, (t' sp) ^ 2 + (τ false ^ 2 + τ true ^ 2) : ℝ) : ℂ)) / 2 := by
      push_cast; ring
    rw [hc, hpyth]
  · have hsimp : (fun ω : BlockSpace b => fun sp => gLocal b sp ω) = Prod.snd := by
      ext ω sp; unfold gLocal; simp [hb]
    rw [hsimp]
    exact measurePreserving_snd.map_eq

-- Per-block trig sums ZLocal and Gaussian sums WLocal
private noncomputable def ZLocal (b : BlockId) (ω : BlockSpace b) : ℝ × ℝ :=
  (∑ p : Elem b, Real.cos (thetaLocal b p ω) / Real.sqrt (p.1 : ℝ),
   ∑ p : Elem b, Real.sin (thetaLocal b p ω) / Real.sqrt (p.1 : ℝ))

private noncomputable def WLocal (b : BlockId) (ω : BlockSpace b) : ℝ × ℝ :=
  (∑ p : Elem b, gLocal b (false, p) ω / Real.sqrt (2 * (p.1 : ℝ)),
   ∑ p : Elem b, gLocal b (true, p) ω / Real.sqrt (2 * (p.1 : ℝ)))

private lemma measurable_ZLocal (b : BlockId) : Measurable (ZLocal b) := by
  unfold ZLocal
  refine Measurable.prodMk ?_ ?_
  · exact Finset.measurable_sum _ fun p _ => (Real.continuous_cos.measurable.comp (measurable_thetaLocal b p)).div_const _
  · exact Finset.measurable_sum _ fun p _ => (Real.continuous_sin.measurable.comp (measurable_thetaLocal b p)).div_const _

private lemma measurable_WLocal (b : BlockId) : Measurable (WLocal b) := by
  unfold WLocal
  refine Measurable.prodMk ?_ ?_
  · exact Finset.measurable_sum _ fun p _ => (measurable_gLocal b (false, p)).div_const _
  · exact Finset.measurable_sum _ fun p _ => (measurable_gLocal b (true, p)).div_const _

private lemma ZLocal_eq_rot {b : BlockId} (hb : isCoupledBlock b = true) (ω : BlockSpace b) :
    ZLocal b ω =
      (Real.sqrt (blockVar b) * walkRad b ω.1.1.1 * (rot2 ω.1.2 (walkDir b ω.1.1.1)).1,
       Real.sqrt (blockVar b) * walkRad b ω.1.1.1 * (rot2 ω.1.2 (walkDir b ω.1.1.1)).2) := by
  have hv : 0 < blockVar b := blockVar_pos_of_coupled hb
  have hwt : ∀ p : Elem b, (1 : ℝ) / Real.sqrt (p.1 : ℝ) = Real.sqrt (blockVar b) * blockWt b p := fun p => by
    unfold blockWt; exact (mul_div_cancel₀ _ (Real.sqrt_pos.mpr hv).ne').symm
  obtain ⟨hwd1, hwd2⟩ := walkRad_mul_walkDir b ω.1.1.1
  ext
  · dsimp only [ZLocal, thetaLocal, rot2]
    have h1 : ∀ p : Elem b, Real.cos (wrap2pi (ω.1.1.1 p + ω.1.2)) / Real.sqrt (p.1 : ℝ) =
        Real.sqrt (blockVar b) * (blockWt b p * Real.cos (ω.1.1.1 p) * Real.cos ω.1.2 -
          blockWt b p * Real.sin (ω.1.1.1 p) * Real.sin ω.1.2) := fun p => by
      rw [cos_wrap2pi, Real.cos_add, div_eq_mul_one_div, hwt p]; ring
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.sum_mul]
    change Real.sqrt (blockVar b) * ((walkVec b ω.1.1.1).1 * Real.cos ω.1.2 -
      (walkVec b ω.1.1.1).2 * Real.sin ω.1.2) = _
    rw [← hwd1, ← hwd2]; ring
  · dsimp only [ZLocal, thetaLocal, rot2]
    have h1 : ∀ p : Elem b, Real.sin (wrap2pi (ω.1.1.1 p + ω.1.2)) / Real.sqrt (p.1 : ℝ) =
        Real.sqrt (blockVar b) * (blockWt b p * Real.cos (ω.1.1.1 p) * Real.sin ω.1.2 +
          blockWt b p * Real.sin (ω.1.1.1 p) * Real.cos ω.1.2) := fun p => by
      rw [sin_wrap2pi, Real.sin_add, div_eq_mul_one_div, hwt p]; ring
    simp_rw [h1, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.sum_mul]
    change Real.sqrt (blockVar b) * ((walkVec b ω.1.1.1).1 * Real.sin ω.1.2 +
      (walkVec b ω.1.1.1).2 * Real.cos ω.1.2) = _
    rw [← hwd1, ← hwd2]; ring

private lemma ZLocal_sub_WLocal_eq {b : BlockId} (hb : isCoupledBlock b = true) (ω : BlockSpace b) :
    (ZLocal b ω).1 - (WLocal b ω).1 =
      Real.sqrt (blockVar b) * (walkRad b ω.1.1.1 - SLocal b ω.1.1) *
        (rot2 ω.1.2 (walkDir b ω.1.1.1)).1 ∧
    (ZLocal b ω).2 - (WLocal b ω).2 =
      Real.sqrt (blockVar b) * (walkRad b ω.1.1.1 - SLocal b ω.1.1) *
        (rot2 ω.1.2 (walkDir b ω.1.1.1)).2 := by
  have hZ := ZLocal_eq_rot hb ω
  have hW1 : (WLocal b ω).1 = Real.sqrt (blockVar b) * (YLocal b ω).1 := by
    simpa [WLocal] using gLocal_sum_eq hb false ω
  have hW2 : (WLocal b ω).2 = Real.sqrt (blockVar b) * (YLocal b ω).2 := by
    simpa [WLocal] using gLocal_sum_eq hb true ω
  constructor
  · rw [congrArg Prod.fst hZ, hW1]; dsimp [YLocal, YLocalCore]; ring
  · rw [congrArg Prod.snd hZ, hW2]; dsimp [YLocal, YLocalCore]; ring

private lemma ZLocal_sub_WLocal_sq {b : BlockId} (hb : isCoupledBlock b = true) (ω : BlockSpace b) :
    ((ZLocal b ω).1 - (WLocal b ω).1) ^ 2 + ((ZLocal b ω).2 - (WLocal b ω).2) ^ 2 =
      blockVar b * (walkRad b ω.1.1.1 - SLocal b ω.1.1) ^ 2 := by
  obtain ⟨h1, h2⟩ := ZLocal_sub_WLocal_eq hb ω
  have hv : 0 ≤ blockVar b := (blockVar_pos_of_coupled hb).le
  have hr := rot2_norm_sq (walkDir_norm_sq b ω.1.1.1) ω.1.2
  rw [h1, h2]
  calc (Real.sqrt (blockVar b) * (walkRad b ω.1.1.1 - SLocal b ω.1.1) * (rot2 ω.1.2 (walkDir b ω.1.1.1)).1) ^ 2 +
        (Real.sqrt (blockVar b) * (walkRad b ω.1.1.1 - SLocal b ω.1.1) * (rot2 ω.1.2 (walkDir b ω.1.1.1)).2) ^ 2
      = (Real.sqrt (blockVar b)) ^ 2 * (walkRad b ω.1.1.1 - SLocal b ω.1.1) ^ 2 *
          ((rot2 ω.1.2 (walkDir b ω.1.1.1)).1 ^ 2 + (rot2 ω.1.2 (walkDir b ω.1.1.1)).2 ^ 2) := by ring
    _ = blockVar b * (walkRad b ω.1.1.1 - SLocal b ω.1.1) ^ 2 := by rw [Real.sq_sqrt hv, hr, mul_one]

-- Transport randQuantile across a MeasurePreserving map
private lemma randQuantile_comp_mp {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {φ : X → Y} (hφ : MeasurePreserving φ μ ν)
    (R : Y → ℝ) (hR : Measurable R) (x : X) (u : ℝ) :
    randQuantile μ (R ∘ φ) (x, u) = randQuantile ν R (φ x, u) := by
  have hcdf : ∀ t, cdfAt μ (R ∘ φ) t = cdfAt ν R t := fun t => by
    unfold cdfAt
    have hpre : {y | (R ∘ φ) y ≤ t} = φ ⁻¹' {z | R z ≤ t} := rfl
    rw [hpre, ← Measure.map_apply hφ.measurable (measurableSet_le hR measurable_const), hφ.map_eq]
  have hleft : ∀ t, cdfLeft μ (R ∘ φ) t = cdfLeft ν R t := fun t => by
    unfold cdfLeft
    have hpre : {y | (R ∘ φ) y < t} = φ ⁻¹' {z | R z < t} := rfl
    rw [hpre, ← Measure.map_apply hφ.measurable (measurableSet_lt hR measurable_const), hφ.map_eq]
  unfold randQuantile
  simp only [Function.comp_apply, hcdf, hleft]

-- Mean zero of ZLocal - WLocal (integrating out α = ω.1.2 first)
private lemma ZLocal_sub_WLocal_mean_zero {b : BlockId} (hb : isCoupledBlock b = true)
    (hint : Integrable (fun ω => (walkRad b ω.1.1.1 - SLocal b ω.1.1) ^ 2) (blockMeasure b)) :
    Integrable (fun ω => ((ZLocal b ω).1 - (WLocal b ω).1) ^ 2) (blockMeasure b) ∧
    Integrable (fun ω => ((ZLocal b ω).2 - (WLocal b ω).2) ^ 2) (blockMeasure b) ∧
    ∫ ω, ((ZLocal b ω).1 - (WLocal b ω).1) ∂(blockMeasure b) = 0 ∧
    ∫ ω, ((ZLocal b ω).2 - (WLocal b ω).2) ∂(blockMeasure b) = 0 := by
  have hv_nn : 0 ≤ blockVar b := (blockVar_pos_of_coupled hb).le
  have hsq_int : Integrable (fun ω => ((ZLocal b ω).1 - (WLocal b ω).1) ^ 2 +
      ((ZLocal b ω).2 - (WLocal b ω).2) ^ 2) (blockMeasure b) := by
    simp_rw [ZLocal_sub_WLocal_sq hb]
    exact hint.const_mul (blockVar b)
  have h1_int : Integrable (fun ω => ((ZLocal b ω).1 - (WLocal b ω).1) ^ 2) (blockMeasure b) :=
    Integrable.mono' hsq_int
      ((((measurable_fst.comp (measurable_ZLocal b)).sub
        (measurable_fst.comp (measurable_WLocal b))).pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        linarith [sq_nonneg ((ZLocal b ω).2 - (WLocal b ω).2)])
  have h2_int : Integrable (fun ω => ((ZLocal b ω).2 - (WLocal b ω).2) ^ 2) (blockMeasure b) :=
    Integrable.mono' hsq_int
      ((((measurable_snd.comp (measurable_ZLocal b)).sub
        (measurable_snd.comp (measurable_WLocal b))).pow_const 2).aestronglyMeasurable)
      (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        linarith [sq_nonneg ((ZLocal b ω).1 - (WLocal b ω).1)])
  let P1 : Measure ((Elem b → ℝ) × ℝ) := (Measure.pi fun _ : Elem b => unif2pi).prod unif01
  have hmp1 : MeasurePreserving (Prod.fst : BlockSpace b → ((Elem b → ℝ) × ℝ) × ℝ)
      (blockMeasure b) (P1.prod unif2pi) := measurePreserving_fst
  have hcos_shift : ∀ φ : ℝ, ∫ α, Real.cos (α + φ) ∂unif2pi = 0 := fun φ => by
    have h1 : (fun α => Real.cos (α + φ)) = fun α => Real.cos (wrap2pi (α + φ)) := by
      ext α; exact (cos_wrap2pi _).symm
    rw [h1, mp_integral_comp (measurePreserving_wrap2pi_add φ) (g := Real.cos) (by fun_prop),
      integral_cos_unif2pi]
  have hsin_shift : ∀ φ : ℝ, ∫ α, Real.sin (α + φ) ∂unif2pi = 0 := fun φ => by
    have h1 : (fun α => Real.sin (α + φ)) = fun α => Real.sin (wrap2pi (α + φ)) := by
      ext α; exact (sin_wrap2pi _).symm
    rw [h1, mp_integral_comp (measurePreserving_wrap2pi_add φ) (g := Real.sin) (by fun_prop),
      integral_sin_unif2pi]
  have hmean1 : ∫ ω, ((ZLocal b ω).1 - (WLocal b ω).1) ∂(blockMeasure b) = 0 := by
    let g1 : ((Elem b → ℝ) × ℝ) × ℝ → ℝ := fun q =>
      Real.sqrt (blockVar b) * (walkRad b q.1.1 - SLocal b q.1) *
        Real.cos (q.2 + angleOfUnit (walkDir b q.1.1))
    have hg1_m : Measurable g1 := by
      unfold g1
      exact (measurable_const.mul (((measurable_walkRad b).comp (measurable_fst.comp measurable_fst)).sub
        ((measurable_SLocal b).comp measurable_fst))).mul
        (Real.continuous_cos.measurable.comp (measurable_snd.add
          (measurable_angleOfUnit.comp ((measurable_walkDir b).comp (measurable_fst.comp measurable_fst)))))
    have heq : (fun ω => (ZLocal b ω).1 - (WLocal b ω).1) = fun ω => g1 ω.1 := by
      ext ω
      rw [(ZLocal_sub_WLocal_eq hb ω).1, rot2_eq_cos_sin (walkDir_norm_sq b ω.1.1.1) ω.1.2]
    have hg1_int : Integrable g1 (P1.prod unif2pi) := by
      have h1_lin : Integrable (fun ω => (ZLocal b ω).1 - (WLocal b ω).1) (blockMeasure b) :=
        Integrable.mono' ((integrable_const (1 : ℝ)).add h1_int)
          (((measurable_fst.comp (measurable_ZLocal b)).sub
            (measurable_fst.comp (measurable_WLocal b))).aestronglyMeasurable)
          (ae_of_all _ fun ω => by
            dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
            nlinarith [sq_nonneg (|(ZLocal b ω).1 - (WLocal b ω).1| - 1), sq_abs ((ZLocal b ω).1 - (WLocal b ω).1)])
      rw [heq] at h1_lin
      exact (hmp1.integrable_comp hg1_m.aestronglyMeasurable).mp h1_lin
    rw [heq, mp_integral_comp hmp1 hg1_m.aestronglyMeasurable, integral_prod _ hg1_int]
    have hzero : ∀ p : (Elem b → ℝ) × ℝ, ∫ α, g1 (p, α) ∂unif2pi = 0 := fun p => by
      dsimp only [g1]; rw [integral_const_mul, hcos_shift, mul_zero]
    simp_rw [hzero]; simp
  have hmean2 : ∫ ω, ((ZLocal b ω).2 - (WLocal b ω).2) ∂(blockMeasure b) = 0 := by
    let g2 : ((Elem b → ℝ) × ℝ) × ℝ → ℝ := fun q =>
      Real.sqrt (blockVar b) * (walkRad b q.1.1 - SLocal b q.1) *
        Real.sin (q.2 + angleOfUnit (walkDir b q.1.1))
    have hg2_m : Measurable g2 := by
      unfold g2
      exact (measurable_const.mul (((measurable_walkRad b).comp (measurable_fst.comp measurable_fst)).sub
        ((measurable_SLocal b).comp measurable_fst))).mul
        (Real.continuous_sin.measurable.comp (measurable_snd.add
          (measurable_angleOfUnit.comp ((measurable_walkDir b).comp (measurable_fst.comp measurable_fst)))))
    have heq : (fun ω => (ZLocal b ω).2 - (WLocal b ω).2) = fun ω => g2 ω.1 := by
      ext ω
      rw [(ZLocal_sub_WLocal_eq hb ω).2, rot2_eq_cos_sin (walkDir_norm_sq b ω.1.1.1) ω.1.2]
    have hg2_int : Integrable g2 (P1.prod unif2pi) := by
      have h2_lin : Integrable (fun ω => (ZLocal b ω).2 - (WLocal b ω).2) (blockMeasure b) :=
        Integrable.mono' ((integrable_const (1 : ℝ)).add h2_int)
          (((measurable_snd.comp (measurable_ZLocal b)).sub
            (measurable_snd.comp (measurable_WLocal b))).aestronglyMeasurable)
          (ae_of_all _ fun ω => by
            dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
            nlinarith [sq_nonneg (|(ZLocal b ω).2 - (WLocal b ω).2| - 1), sq_abs ((ZLocal b ω).2 - (WLocal b ω).2)])
      rw [heq] at h2_lin
      exact (hmp1.integrable_comp hg2_m.aestronglyMeasurable).mp h2_lin
    rw [heq, mp_integral_comp hmp1 hg2_m.aestronglyMeasurable, integral_prod _ hg2_int]
    have hzero : ∀ p : (Elem b → ℝ) × ℝ, ∫ α, g2 (p, α) ∂unif2pi = 0 := fun p => by
      dsimp only [g2]; rw [integral_const_mul, hsin_shift, mul_zero]
    simp_rw [hzero]; simp
  exact ⟨h1_int, h2_int, hmean1, hmean2⟩

-- Per-block L^2 coupling bound (handles BOTH small-card and large-card blocks uniformly!)
private lemma block_coupling_l2_bound (k j : ℕ)
    (hb : isCoupledBlock (Sum.inr (k, j)) = true) :
    let b : BlockId := Sum.inr (k, j)
    Integrable (fun ω => (walkRad b ω.1.1.1 - SLocal b ω.1.1) ^ 2) (blockMeasure b) ∧
    ∫ ω, (((ZLocal b ω).1 - (WLocal b ω).1) ^ 2 + ((ZLocal b ω).2 - (WLocal b ω).2) ^ 2)
      ∂(blockMeasure b) ≤
      54 * Real.exp (-(k : ℝ) / 2) + 2 * 10 ^ 5 * blockVar b * Real.exp (-(k : ℝ) / 640) := by
  intro b
  let m := Fintype.card (Elem b)
  let e : Elem b ≃ Fin m := Fintype.equivFin (Elem b)
  let c : Fin m → ℝ := fun i => blockWt b (e.symm i)
  have hc_nn : ∀ i, 0 ≤ c i := fun i => blockWt_nonneg b (e.symm i)
  have hsum_c : ∑ i : Fin m, (c i) ^ 2 = 1 := by
    rw [← sum_blockWt_sq hb]
    exact Equiv.sum_comp e.symm (fun p : Elem b => (blockWt b p) ^ 2)
  let Pθ : Measure (Elem b → ℝ) := Measure.pi fun _ : Elem b => unif2pi
  let Pfin : Measure (Fin m → ℝ) := Measure.pi fun _ : Fin m => unif2pi
  let φ : (Elem b → ℝ) → (Fin m → ℝ) := MeasurableEquiv.piCongrLeft (fun _ => ℝ) e
  have hφ_mp : MeasurePreserving φ Pθ Pfin :=
    measurePreserving_piCongrLeft (fun _ : Fin m => unif2pi) e
  let Rfin : (Fin m → ℝ) → ℝ := fun θ =>
    Real.sqrt ((∑ i, c i * Real.cos (θ i)) ^ 2 + (∑ i, c i * Real.sin (θ i)) ^ 2)
  have hRfin_m : Measurable Rfin := by fun_prop
  have hR_eq : walkRad b = Rfin ∘ φ := by
    ext th
    dsimp only [walkRad, walkVec, Rfin, Function.comp_apply, φ, MeasurableEquiv.coe_piCongrLeft]
    have hcos : ∑ i : Fin m, c i * Real.cos (Equiv.piCongrLeft (fun _ => ℝ) e th i) =
        ∑ p : Elem b, blockWt b p * Real.cos (th p) := by
      have hterm : ∀ i : Fin m, c i * Real.cos (Equiv.piCongrLeft (fun _ => ℝ) e th i) =
          blockWt b (e.symm i) * Real.cos (th (e.symm i)) := fun i => by
        simp [c, Equiv.piCongrLeft_apply]
      simp_rw [hterm]
      exact Equiv.sum_comp e.symm (fun p : Elem b => blockWt b p * Real.cos (th p))
    have hsin : ∑ i : Fin m, c i * Real.sin (Equiv.piCongrLeft (fun _ => ℝ) e th i) =
        ∑ p : Elem b, blockWt b p * Real.sin (th p) := by
      have hterm : ∀ i : Fin m, c i * Real.sin (Equiv.piCongrLeft (fun _ => ℝ) e th i) =
          blockWt b (e.symm i) * Real.sin (th (e.symm i)) := fun i => by
        simp [c, Equiv.piCongrLeft_apply]
      simp_rw [hterm]
      exact Equiv.sum_comp e.symm (fun p : Elem b => blockWt b p * Real.sin (th p))
    simp only [MeasurableEquiv.coe_piCongrLeft]
    rw [hcos, hsin]
  let Sfin : (Fin m → ℝ) × ℝ → ℝ := fun q => Real.sqrt (-Real.log (1 - randQuantile Pfin Rfin q))
  have hSfin_m : Measurable Sfin := by
    unfold Sfin
    exact ((measurable_const.sub (measurable_randQuantile Pfin Rfin hRfin_m)).log.neg).sqrt
  have hS_eq : ∀ p : (Elem b → ℝ) × ℝ, SLocal b p = Sfin (φ p.1, p.2) := fun p => by
    dsimp only [SLocal, VLocal, Sfin]
    rw [hR_eq, randQuantile_comp_mp hφ_mp Rfin hRfin_m p.1 p.2]
  let ψ : BlockSpace b → (Fin m → ℝ) × ℝ := fun ω => (φ ω.1.1.1, ω.1.1.2)
  have hψ_mp : MeasurePreserving ψ (blockMeasure b) (Pfin.prod unif01) :=
    (hφ_mp.prod (MeasurePreserving.id unif01)).comp (measurePreserving_fst.comp measurePreserving_fst)
  have hdiff_eq : (fun ω : BlockSpace b => (walkRad b ω.1.1.1 - SLocal b ω.1.1) ^ 2) =
      (fun q : (Fin m → ℝ) × ℝ => (Rfin q.1 - Sfin q) ^ 2) ∘ ψ := by
    ext ω; dsimp only [Function.comp_apply, ψ]; rw [hR_eq, hS_eq]; rfl
  have hbasic := radial_l2_basic c hsum_c
  have hint_diff : Integrable (fun ω => (walkRad b ω.1.1.1 - SLocal b ω.1.1) ^ 2) (blockMeasure b) := by
    rw [hdiff_eq]; exact hψ_mp.integrable_comp_of_integrable hbasic.1
  refine ⟨hint_diff, ?_⟩
  simp_rw [ZLocal_sub_WLocal_sq (b := b) hb]
  rw [integral_const_mul, hdiff_eq]
  change blockVar b * ∫ x : BlockSpace b, (Rfin (ψ x).1 - Sfin (ψ x)) ^ 2 ∂(blockMeasure b) ≤ _
  rw [mp_integral_comp hψ_mp (g := fun q => (Rfin q.1 - Sfin q) ^ 2)
    (((hRfin_m.comp measurable_fst).sub hSfin_m).pow_const 2).aestronglyMeasurable]
  have hv_pos : 0 < blockVar b := blockVar_pos_of_coupled hb
  have hcard_eq : (m : ℝ) = ((blockMembers b).card : ℝ) := by
    dsimp [m]; rw [Fintype.card_coe]
  have hp_lo : ∀ p : Elem b, Real.exp (k : ℝ) ≤ (p.1 : ℝ) := fun p => by
    have ⟨_, hp3, hkey⟩ := block_elem_prime_ge_three p
    have hk : blockK p.1 = k := congrArg Prod.fst hkey
    rw [← hk]; exact exp_blockK_le hp3
  have hp_hi : ∀ p : Elem b, (p.1 : ℝ) < Real.exp ((k : ℝ) + 1) := fun p => by
    have ⟨_, hp3, hkey⟩ := block_elem_prime_ge_three p
    have hk : blockK p.1 = k := congrArg Prod.fst hkey
    rw [← hk]; exact lt_exp_blockK_succ hp3
  by_cases hcard : (m : ℝ) < Real.exp ((k : ℝ) / 2)
  · have hv_le : blockVar b ≤ Real.exp (-(k : ℝ) / 2) := by
      unfold blockVar
      calc ∑ p : Elem b, (1 : ℝ) / (p.1 : ℝ)
          ≤ ∑ _p : Elem b, Real.exp (-(k : ℝ)) := Finset.sum_le_sum fun p _ => by
            rw [Real.exp_neg, one_div]
            exact inv_anti₀ (Real.exp_pos _) (hp_lo p)
        _ = (m : ℝ) * Real.exp (-(k : ℝ)) := by simp [m]
        _ ≤ Real.exp ((k : ℝ) / 2) * Real.exp (-(k : ℝ)) :=
            mul_le_mul_of_nonneg_right hcard.le (Real.exp_pos _).le
        _ = Real.exp (-(k : ℝ) / 2) := by rw [← Real.exp_add]; congr 1; ring
    have h1 : blockVar b * ∫ q, (Rfin q.1 - Sfin q) ^ 2 ∂(Pfin.prod unif01) ≤
        54 * Real.exp (-(k : ℝ) / 2) := by
      calc blockVar b * ∫ q, (Rfin q.1 - Sfin q) ^ 2 ∂(Pfin.prod unif01)
          ≤ blockVar b * 54 := mul_le_mul_of_nonneg_left hbasic.2 hv_pos.le
        _ ≤ Real.exp (-(k : ℝ) / 2) * 54 := mul_le_mul_of_nonneg_right hv_le (by norm_num)
        _ = 54 * Real.exp (-(k : ℝ) / 2) := by ring
    have h2 : 0 ≤ 2 * 10 ^ 5 * blockVar b * Real.exp (-(k : ℝ) / 640) := by positivity
    linarith
  · push Not at hcard
    have hv_ge : Real.exp (-(k : ℝ) / 2 - 1) ≤ blockVar b := by
      unfold blockVar
      calc Real.exp (-(k : ℝ) / 2 - 1)
          = Real.exp ((k : ℝ) / 2) * Real.exp (-((k : ℝ) + 1)) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ (m : ℝ) * Real.exp (-((k : ℝ) + 1)) :=
            mul_le_mul_of_nonneg_right hcard (Real.exp_pos _).le
        _ = ∑ _p : Elem b, Real.exp (-((k : ℝ) + 1)) := by simp [m]
        _ ≤ ∑ p : Elem b, (1 : ℝ) / (p.1 : ℝ) := Finset.sum_le_sum fun p _ => by
            rw [Real.exp_neg, one_div]
            have hp0 : (0 : ℝ) < (p.1 : ℝ) := lt_of_lt_of_le (Real.exp_pos _) (hp_lo p)
            exact inv_anti₀ hp0 (hp_hi p).le
    let ρ : ℝ := Real.exp (1 / 2 - (k : ℝ) / 4)
    have hρ_pos : 0 < ρ := Real.exp_pos _
    have hρ_ub : ∀ i : Fin m, c i ≤ ρ := fun i => by
      have hsq : (c i) ^ 2 ≤ ρ ^ 2 := by
        dsimp only [c, blockWt, ρ]
        rw [div_pow, one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hv_pos.le,
          ← Real.exp_nat_mul]
        have hnum : ((e.symm i).1 : ℝ)⁻¹ ≤ Real.exp (-(k : ℝ)) := by
          rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos _) (hp_lo (e.symm i))
        have hden : (blockVar b)⁻¹ ≤ Real.exp ((k : ℝ) / 2 + 1) := by
          have := inv_anti₀ (Real.exp_pos _) hv_ge
          rwa [← Real.exp_neg, show -(-(k : ℝ) / 2 - 1) = (k : ℝ) / 2 + 1 by ring] at this
        rw [div_eq_mul_inv]
        calc ((e.symm i).1 : ℝ)⁻¹ * (blockVar b)⁻¹
            ≤ Real.exp (-(k : ℝ)) * Real.exp ((k : ℝ) / 2 + 1) :=
              mul_le_mul hnum hden (inv_nonneg.mpr hv_pos.le) (Real.exp_pos _).le
          _ = Real.exp (((2 : ℕ) : ℝ) * (1 / 2 - (k : ℝ) / 4)) := by
              rw [← Real.exp_add]; congr 1; push_cast; ring
      exact le_of_sq_le_sq hsq hρ_pos.le
    have hcoup := (radial_l2_coupling c hc_nn hsum_c hρ_pos hρ_ub).2
    have hpow : ρ ^ (1 / 160 : ℝ) ≤ 2 * Real.exp (-(k : ℝ) / 640) := by
      dsimp only [ρ]
      rw [← Real.exp_mul, show (1 / 2 - (k : ℝ) / 4) * (1 / 160) = 1 / 320 + (-(k : ℝ) / 640) by ring,
        Real.exp_add]
      have he320 : Real.exp (1 / 320 : ℝ) ≤ 2 := by
        have h1 : Real.exp (1 / 320 : ℝ) * (1 - 1 / 320 : ℝ) ≤ 1 := by
          have h2 : (1 - 1 / 320 : ℝ) ≤ Real.exp (-(1 / 320 : ℝ)) := by
            linarith [Real.add_one_le_exp (-(1 / 320 : ℝ))]
          have h3 := mul_le_mul_of_nonneg_left h2 (Real.exp_pos (1 / 320 : ℝ)).le
          rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at h3
        linarith
      exact mul_le_mul_of_nonneg_right he320 (Real.exp_pos _).le
    have h1 : blockVar b * ∫ q, (Rfin q.1 - Sfin q) ^ 2 ∂(Pfin.prod unif01) ≤
        2 * 10 ^ 5 * blockVar b * Real.exp (-(k : ℝ) / 640) := by
      calc blockVar b * ∫ q, (Rfin q.1 - Sfin q) ^ 2 ∂(Pfin.prod unif01)
          ≤ blockVar b * ((10 ^ 5 : ℝ) * ρ ^ (1 / 160 : ℝ)) :=
            mul_le_mul_of_nonneg_left hcoup hv_pos.le
        _ ≤ blockVar b * ((10 ^ 5 : ℝ) * (2 * Real.exp (-(k : ℝ) / 640))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow (by positivity)) hv_pos.le
        _ = 2 * 10 ^ 5 * blockVar b * Real.exp (-(k : ℝ) / 640) := by ring
    have h2 : 0 ≤ 54 * Real.exp (-(k : ℝ) / 2) := by positivity
    linarith


-- ============================================================================
-- Section 5: Global product space, elementary Sobolev & L^2 bounds, OMA.solution
-- ============================================================================

private abbrev GlobalSpace : Type := (b : BlockId) → BlockSpace b

private noncomputable def globalMeasure : Measure GlobalSpace :=
  Measure.infinitePi blockMeasure

private instance instIsProbGlobalMeasure : IsProbabilityMeasure globalMeasure := by
  unfold globalMeasure
  infer_instance

private lemma globalMeasure_map_eval (b : BlockId) :
    globalMeasure.map (fun ω : GlobalSpace => ω b) = blockMeasure b :=
  (measurePreserving_eval_infinitePi blockMeasure b).map_eq

private lemma pi_map_eval_eq {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : (i : ι) → Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    (i : ι) : (Measure.pi μ).map (fun f => f i) = μ i :=
  (measurePreserving_eval μ i).map_eq

private noncomputable def thetaGlobal (p : ℕ) (ω : GlobalSpace) : ℝ :=
  thetaLocal (owner p) ⟨p, mem_blockMembers_owner p⟩ (ω (owner p))

private noncomputable def gGlobal (sp : Bool × ℕ) (ω : GlobalSpace) : ℝ :=
  gLocal (owner sp.2) (sp.1, ⟨sp.2, mem_blockMembers_owner sp.2⟩) (ω (owner sp.2))

private lemma measurable_thetaGlobal (p : ℕ) : Measurable (thetaGlobal p) :=
  (measurable_thetaLocal (owner p) ⟨p, mem_blockMembers_owner p⟩).comp
    (measurable_pi_apply (owner p))

private lemma measurable_gGlobal (sp : Bool × ℕ) : Measurable (gGlobal sp) :=
  (measurable_gLocal (owner sp.2) (sp.1, ⟨sp.2, mem_blockMembers_owner sp.2⟩)).comp
    (measurable_pi_apply (owner sp.2))

private lemma thetaGlobal_law (p : ℕ) :
    globalMeasure.map (thetaGlobal p) = unif2pi := by
  let b := owner p
  let q : Elem b := ⟨p, mem_blockMembers_owner p⟩
  have h1 : thetaGlobal p = (fun f : Elem b → ℝ => f q) ∘
      (fun x : BlockSpace b => fun r : Elem b => thetaLocal b r x) ∘
      (fun ω : GlobalSpace => ω b) := rfl
  have hm_eval : Measurable (fun ω : GlobalSpace => ω b) := measurable_pi_apply b
  have hm_loc : Measurable (fun x : BlockSpace b => fun r : Elem b => thetaLocal b r x) :=
    measurable_pi_lambda _ fun r => measurable_thetaLocal b r
  have hm_q : Measurable (fun f : Elem b → ℝ => f q) := measurable_pi_apply q
  rw [h1, ← Measure.map_map hm_q (hm_loc.comp hm_eval), ← Measure.map_map hm_loc hm_eval,
    globalMeasure_map_eval b, thetaLocal_joint_law b, pi_map_eval_eq _ q]

private lemma thetaGlobal_uniform (p : ℕ) :
    pdf.IsUniform (thetaGlobal p) (Icc (0 : ℝ) (2 * Real.pi)) globalMeasure :=
  thetaGlobal_law p

private lemma thetaGlobal_iIndepFun : iIndepFun thetaGlobal globalMeasure := by
  let X : (b : BlockId) → Elem b → GlobalSpace → ℝ := fun b q ω => thetaLocal b q (ω b)
  have mX : ∀ b q, Measurable (X b q) := fun b q =>
    (measurable_thetaLocal b q).comp (measurable_pi_apply b)
  have h1 : iIndepFun (fun b ω => (X b · ω)) globalMeasure :=
    iIndepFun_infinitePi (P := blockMeasure)
      (X := fun b x q => thetaLocal b q x)
      (fun b => measurable_pi_lambda _ fun q => measurable_thetaLocal b q)
  have h2 : ∀ b, iIndepFun (X b) globalMeasure := fun b => by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun q => (mX b q).aemeasurable)]
    have hm_eval : Measurable (fun ω : GlobalSpace => ω b) := measurable_pi_apply b
    have hm_loc : Measurable (fun x : BlockSpace b => fun q : Elem b => thetaLocal b q x) :=
      measurable_pi_lambda _ fun q => measurable_thetaLocal b q
    have hL : globalMeasure.map (fun ω q => X b q ω) = Measure.pi fun _ : Elem b => unif2pi := by
      have hc : (fun ω q => X b q ω) = (fun x q => thetaLocal b q x) ∘ (fun ω : GlobalSpace => ω b) := rfl
      rw [hc, ← Measure.map_map hm_loc hm_eval, globalMeasure_map_eval b, thetaLocal_joint_law b]
    have hR : ∀ q : Elem b, globalMeasure.map (X b q) = unif2pi := fun q => by
      have hc : X b q = (fun f : Elem b → ℝ => f q) ∘
          ((fun x r => thetaLocal b r x) ∘ (fun ω : GlobalSpace => ω b)) := rfl
      rw [hc, ← Measure.map_map (measurable_pi_apply q) (hm_loc.comp hm_eval),
        ← Measure.map_map hm_loc hm_eval,
        globalMeasure_map_eval b, thetaLocal_joint_law b, pi_map_eval_eq _ q]
    rw [hL]; simp_rw [hR]
  have hunc := iIndepFun_uncurry mX h1 h2
  let idx : ℕ → (b : BlockId) × Elem b := fun p => ⟨owner p, ⟨p, mem_blockMembers_owner p⟩⟩
  have hinj : Function.Injective idx := fun p1 p2 h =>
    congrArg (fun z : (b : BlockId) × Elem b => z.2.1) h
  change iIndepFun (fun p => (fun z : (b : BlockId) × Elem b => X z.1 z.2) (idx p)) globalMeasure
  exact hunc.precomp (g := idx) hinj

private lemma gGlobal_law (sp : Bool × ℕ) :
    globalMeasure.map (gGlobal sp) = gaussianReal 0 1 := by
  let b := owner sp.2
  let q : Bool × Elem b := (sp.1, ⟨sp.2, mem_blockMembers_owner sp.2⟩)
  have h1 : gGlobal sp = (fun f : Bool × Elem b → ℝ => f q) ∘
      (fun x : BlockSpace b => fun r : Bool × Elem b => gLocal b r x) ∘
      (fun ω : GlobalSpace => ω b) := rfl
  have hm_eval : Measurable (fun ω : GlobalSpace => ω b) := measurable_pi_apply b
  have hm_loc : Measurable (fun x : BlockSpace b => fun r : Bool × Elem b => gLocal b r x) :=
    measurable_pi_lambda _ fun r => measurable_gLocal b r
  have hm_q : Measurable (fun f : Bool × Elem b → ℝ => f q) := measurable_pi_apply q
  rw [h1, ← Measure.map_map hm_q (hm_loc.comp hm_eval), ← Measure.map_map hm_loc hm_eval,
    globalMeasure_map_eval b, gLocal_joint_law b, pi_map_eval_eq _ q]

private lemma gGlobal_hasLaw (sp : Bool × ℕ) :
    HasLaw (gGlobal sp) (gaussianReal 0 1) globalMeasure :=
  ⟨(measurable_gGlobal sp).aemeasurable, gGlobal_law sp⟩

private lemma gGlobal_iIndepFun : iIndepFun gGlobal globalMeasure := by
  let X : (b : BlockId) → (Bool × Elem b) → GlobalSpace → ℝ := fun b q ω => gLocal b q (ω b)
  have mX : ∀ b q, Measurable (X b q) := fun b q =>
    (measurable_gLocal b q).comp (measurable_pi_apply b)
  have h1 : iIndepFun (fun b ω => (X b · ω)) globalMeasure :=
    iIndepFun_infinitePi (P := blockMeasure)
      (X := fun b x q => gLocal b q x)
      (fun b => measurable_pi_lambda _ fun q => measurable_gLocal b q)
  have h2 : ∀ b, iIndepFun (X b) globalMeasure := fun b => by
    rw [iIndepFun_iff_map_fun_eq_pi_map (fun q => (mX b q).aemeasurable)]
    have hm_eval : Measurable (fun ω : GlobalSpace => ω b) := measurable_pi_apply b
    have hm_loc : Measurable (fun x : BlockSpace b => fun q : Bool × Elem b => gLocal b q x) :=
      measurable_pi_lambda _ fun q => measurable_gLocal b q
    have hL : globalMeasure.map (fun ω q => X b q ω) =
        Measure.pi fun _ : Bool × Elem b => gaussianReal 0 1 := by
      have hc : (fun ω q => X b q ω) = (fun x q => gLocal b q x) ∘ (fun ω : GlobalSpace => ω b) := rfl
      rw [hc, ← Measure.map_map hm_loc hm_eval, globalMeasure_map_eval b, gLocal_joint_law b]
    have hR : ∀ q : Bool × Elem b, globalMeasure.map (X b q) = gaussianReal 0 1 := fun q => by
      have hc : X b q = (fun f : Bool × Elem b → ℝ => f q) ∘
          ((fun x r => gLocal b r x) ∘ (fun ω : GlobalSpace => ω b)) := rfl
      rw [hc, ← Measure.map_map (measurable_pi_apply q) (hm_loc.comp hm_eval),
        ← Measure.map_map hm_loc hm_eval,
        globalMeasure_map_eval b, gLocal_joint_law b, pi_map_eval_eq _ q]
    rw [hL]; simp_rw [hR]
  have hunc := iIndepFun_uncurry mX h1 h2
  let idx : Bool × ℕ → (b : BlockId) × (Bool × Elem b) :=
    fun sp => ⟨owner sp.2, (sp.1, ⟨sp.2, mem_blockMembers_owner sp.2⟩)⟩
  have hinj : Function.Injective idx := fun sp1 sp2 h => by
    have h1 : sp1.1 = sp2.1 := congrArg (fun z : (b : BlockId) × (Bool × Elem b) => z.2.1) h
    have h2 : sp1.2 = sp2.2 := congrArg (fun z : (b : BlockId) × (Bool × Elem b) => z.2.2.1) h
    exact Prod.ext h1 h2
  change iIndepFun (fun sp => (fun z : (b : BlockId) × (Bool × Elem b) => X z.1 z.2) (idx sp)) globalMeasure
  exact hunc.precomp (g := idx) hinj

-- Section 5.1: Elementary series, Sobolev, and zero-Fubini orthogonal L^2 bounds

private lemma sum_inv_sq_le_two (M : ℕ) :
    ∑ k ∈ Finset.Ico 1 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  induction M with
  | zero => simp
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · by_cases hn1 : n = 1
      · subst hn1; simp
      · have hn2 : 2 ≤ n := by omega
        have hsplit : Finset.Ico 1 (n + 1) = insert n (Finset.Ico 1 n) := by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        have hnotmem : n ∉ Finset.Ico 1 n := by simp
        -- Prove stronger inductive claim: ∑_{k=1}^{n-1} 1/k^2 ≤ 2 - 1/(n-1)
        have hstrong : ∀ m : ℕ, 1 ≤ m →
            ∑ k ∈ Finset.Ico 1 (m + 1), (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 - 1 / (m : ℝ) := by
          intro m hm
          induction m with
          | zero => omega
          | succ r ihr =>
            by_cases hr : r = 0
            · subst hr; simp; norm_num
            · have hr1 : 1 ≤ r := by omega
              have hsp : Finset.Ico 1 (r + 1 + 1) = insert (r + 1) (Finset.Ico 1 (r + 1)) := by
                ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              rw [hsp, Finset.sum_insert (by simp)]
              have hih := ihr hr1
              have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
              have hr1pos : (0 : ℝ) < (r : ℝ) + 1 := by linarith
              have hstep : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
                push_cast
                rw [div_sub_div _ _ hrpos.ne' hr1pos.ne']
                have hnum : (1 : ℝ) * ((r : ℝ) + 1) - (r : ℝ) * 1 = 1 := by ring
                rw [hnum, div_le_div_iff₀ (by positivity) (by positivity)]
                nlinarith
              linarith
        have h1 := hstrong n (by omega)
        have hpos : (0 : ℝ) < 1 / (n : ℝ) := by
          have : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
          positivity
        linarith

private lemma pow_mul_exp_neg_le (d : ℕ) {c : ℝ} (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k) :
    (k : ℝ) ^ d * Real.exp (-c * (k : ℝ)) ≤
      (((d + 2).factorial : ℝ) / c ^ (d + 2)) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hck : 0 ≤ c * (k : ℝ) := by positivity
  have hsum := Real.sum_le_exp_of_nonneg hck (d + 3)
  have hterm : (c * (k : ℝ)) ^ (d + 2) / ((d + 2).factorial : ℝ) ≤ Real.exp (c * (k : ℝ)) := by
    have hmem : d + 2 ∈ Finset.range (d + 3) := Finset.mem_range.mpr (by omega)
    have hle := Finset.single_le_sum (f := fun i => (c * (k : ℝ)) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) hmem
    linarith
  have hmul := mul_le_mul_of_nonneg_right hterm (Real.exp_pos (-c * (k : ℝ))).le
  have hexp1 : Real.exp (c * (k : ℝ)) * Real.exp (-c * (k : ℝ)) = 1 := by
    rw [← Real.exp_add]; simp
  rw [hexp1] at hmul
  have hfac_pos : (0 : ℝ) < ((d + 2).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (d + 2)
  have hrearr : (c ^ (d + 2) * (k : ℝ) ^ 2 / ((d + 2).factorial : ℝ)) *
      ((k : ℝ) ^ d * Real.exp (-c * (k : ℝ))) ≤ 1 := by
    have heq : (c ^ (d + 2) * (k : ℝ) ^ 2 / ((d + 2).factorial : ℝ)) *
        ((k : ℝ) ^ d * Real.exp (-c * (k : ℝ))) =
        (c * (k : ℝ)) ^ (d + 2) / ((d + 2).factorial : ℝ) * Real.exp (-c * (k : ℝ)) := by
      rw [mul_pow, pow_add]; ring
    rw [heq]; exact hmul
  have hcoef_pos : 0 < c ^ (d + 2) * (k : ℝ) ^ 2 / ((d + 2).factorial : ℝ) := by positivity
  have hdiv := (le_div_iff₀' hcoef_pos).mpr hrearr
  have hrhs : 1 / (c ^ (d + 2) * (k : ℝ) ^ 2 / ((d + 2).factorial : ℝ)) =
      (((d + 2).factorial : ℝ) / c ^ (d + 2)) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
    field_simp
  rwa [hrhs] at hdiv

private lemma exp_le_one_add_four_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ 1 + 4 * x := by
  by_cases hx : x ≤ 1 / 2
  · have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
    have h2 : Real.exp x * (1 - x) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos x).le
      rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    have h3 : 1 ≤ (1 + 4 * x) * (1 - x) := by nlinarith
    have h1mx : 0 < 1 - x := by linarith
    nlinarith
  · push Not at hx
    have h1 : Real.exp x ≤ Real.exp 1 := Real.exp_le_exp.mpr hx1
    linarith [exp_one_lt_three]

private lemma card_nat_interval_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (S : Finset ℕ) (hS : ∀ n ∈ S, a ≤ (n : ℝ) ∧ (n : ℝ) ≤ b) :
    (S.card : ℝ) ≤ b - a + 1 := by
  by_cases hne : S.Nonempty
  · let lo := ⌈a⌉₊
    let hi := ⌊b⌋₊
    have hsub : S ⊆ Finset.Icc lo hi := fun n hn => by
      obtain ⟨h1, h2⟩ := hS n hn
      exact Finset.mem_Icc.mpr ⟨Nat.ceil_le.mpr h1, Nat.le_floor h2⟩
    have hlo_hi : lo ≤ hi := by
      obtain ⟨n0, hn0⟩ := hne
      have hm := Finset.mem_Icc.mp (hsub hn0)
      exact le_trans hm.1 hm.2
    have hcard : S.card ≤ hi + 1 - lo := by
      simpa [Nat.card_Icc] using Finset.card_le_card hsub
    have hcast : (S.card : ℝ) ≤ (hi : ℝ) + 1 - (lo : ℝ) := by
      have h1 : (S.card : ℝ) ≤ ((hi + 1 - lo : ℕ) : ℝ) := by exact_mod_cast hcard
      rw [Nat.cast_sub (by omega : lo ≤ hi + 1), Nat.cast_add, Nat.cast_one] at h1
      exact h1
    have hhi : (hi : ℝ) ≤ b := Nat.floor_le (le_trans ha hab)
    have hlo : a ≤ (lo : ℝ) := Nat.le_ceil a
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp; linarith

private lemma blockVar_single_le {k j : ℕ} (hk : 1 ≤ k) :
    blockVar (Sum.inr (k, j)) ≤ 4 / (k : ℝ) ^ 3 + Real.exp (-(k : ℝ)) := by
  let b : BlockId := Sum.inr (k, j)
  by_cases hne : (blockMembers b).Nonempty
  · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    let a := anchor k j
    have ha_ge : (k : ℝ) ≤ a := by
      dsimp only [a, anchor]
      have : (0 : ℝ) ≤ (j : ℝ) / (k : ℝ) ^ 3 := by positivity
      linarith
    have hmem_bd : ∀ p ∈ blockMembers b,
        Real.exp a ≤ (p : ℝ) ∧ (p : ℝ) ≤ Real.exp (a + 1 / (k : ℝ) ^ 3) := fun p hp => by
      have ⟨_, hp3, hkey⟩ := block_elem_prime_ge_three ⟨p, hp⟩
      have hkp : blockK p = k := congrArg Prod.fst hkey
      have hjp : blockJ p = j := congrArg Prod.snd hkey
      have hab := anchor_bounds hp3
      rw [hkp, hjp] at hab
      have hp3' : 3 ≤ p := hp3
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      constructor
      · have := Real.exp_le_exp.mpr hab.1; rwa [Real.exp_log hp_pos] at this
      · have := Real.exp_le_exp.mpr hab.2.1.le; rwa [Real.exp_log hp_pos] at this
    have hcard : ((blockMembers b).card : ℝ) ≤
        Real.exp (a + 1 / (k : ℝ) ^ 3) - Real.exp a + 1 :=
      card_nat_interval_le (Real.exp_pos _).le
        (Real.exp_le_exp.mpr (by linarith [show (0 : ℝ) ≤ 1 / (k : ℝ) ^ 3 by positivity]))
        (blockMembers b) hmem_bd
    have hinv_k3 : 1 / (k : ℝ) ^ 3 ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have : (1 : ℝ) ^ 3 ≤ (k : ℝ) ^ 3 := pow_le_pow_left₀ zero_le_one hk1 3
      linarith
    have hexp_diff : Real.exp (a + 1 / (k : ℝ) ^ 3) - Real.exp a ≤
        4 * Real.exp a / (k : ℝ) ^ 3 := by
      rw [Real.exp_add]
      have h1 := exp_le_one_add_four_mul (by positivity : 0 ≤ 1 / (k : ℝ) ^ 3) hinv_k3
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos a).le
      have h3 : Real.exp a * (1 + 4 * (1 / (k : ℝ) ^ 3)) = Real.exp a + 4 * Real.exp a / (k : ℝ) ^ 3 := by ring
      linarith
    have hsum : blockVar b ≤ ((blockMembers b).card : ℝ) * Real.exp (-a) := by
      unfold blockVar
      calc ∑ p : Elem b, (1 : ℝ) / (p.1 : ℝ)
          ≤ ∑ _p : Elem b, Real.exp (-a) := Finset.sum_le_sum fun p _ => by
            rw [Real.exp_neg, one_div]
            exact inv_anti₀ (Real.exp_pos a) (hmem_bd p.1 p.2).1
        _ = ((blockMembers b).card : ℝ) * Real.exp (-a) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
    have h1 : ((blockMembers b).card : ℝ) * Real.exp (-a) ≤
        (4 * Real.exp a / (k : ℝ) ^ 3 + 1) * Real.exp (-a) :=
      mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
    have h2 : (4 * Real.exp a / (k : ℝ) ^ 3 + 1) * Real.exp (-a) =
        4 / (k : ℝ) ^ 3 + Real.exp (-a) := by
      rw [add_mul, one_mul, div_mul_eq_mul_div, mul_assoc, ← Real.exp_add, add_neg_cancel,
        Real.exp_zero, mul_one]
    have h3 : Real.exp (-a) ≤ Real.exp (-(k : ℝ)) := Real.exp_le_exp.mpr (by linarith)
    linarith
  · have hemp : blockMembers b = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    have hv0 : blockVar b = 0 := by
      unfold blockVar
      apply Finset.sum_eq_zero
      intro p _
      have : p.1 ∈ (∅ : Finset ℕ) := hemp ▸ p.2
      exact False.elim (Finset.notMem_empty _ this)
    rw [hv0]; positivity

private lemma dyadic_prime_var_le {k : ℕ} (_hk : 1 ≤ k) :
    ∑ p ∈ (Finset.range (3 ^ (k + 1))).filter (fun p => p.Prime ∧ 3 ≤ p ∧ blockK p = k),
      (1 : ℝ) / (p : ℝ) ≤ 4 := by
  let S := (Finset.range (3 ^ (k + 1))).filter (fun p => p.Prime ∧ 3 ≤ p ∧ blockK p = k)
  have hmem : ∀ p ∈ S, Real.exp (k : ℝ) ≤ (p : ℝ) ∧ (p : ℝ) ≤ Real.exp ((k : ℝ) + 1) := fun p hp => by
    simp only [S, Finset.mem_filter, Finset.mem_range] at hp
    have hlo := exp_blockK_le hp.2.2.1
    have hhi := lt_exp_blockK_succ hp.2.2.1
    rw [hp.2.2.2] at hlo hhi
    exact ⟨hlo, hhi.le⟩
  have hcard : (S.card : ℝ) ≤ Real.exp ((k : ℝ) + 1) - Real.exp (k : ℝ) + 1 :=
    card_nat_interval_le (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) S hmem
  have hcard4 : (S.card : ℝ) ≤ 4 * Real.exp (k : ℝ) := by
    have he1 : Real.exp ((k : ℝ) + 1) = Real.exp (k : ℝ) * Real.exp 1 := Real.exp_add _ _
    have hge1 : (1 : ℝ) ≤ Real.exp (k : ℝ) := Real.one_le_exp (Nat.cast_nonneg k)
    have hlt3 := exp_one_lt_three
    nlinarith [Real.exp_pos (k : ℝ)]
  calc ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
      ≤ ∑ _p ∈ S, Real.exp (-(k : ℝ)) := Finset.sum_le_sum fun p hp => by
        rw [Real.exp_neg, one_div]
        exact inv_anti₀ (Real.exp_pos _) (hmem p hp).1
    _ = (S.card : ℝ) * Real.exp (-(k : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (4 * Real.exp (k : ℝ)) * Real.exp (-(k : ℝ)) :=
        mul_le_mul_of_nonneg_right hcard4 (Real.exp_pos _).le
    _ = 4 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]

private lemma sSup_sub_le_of_bdd {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    {M : ℝ} (hM : ∀ h ∈ Icc (0 : ℝ) 1, |f h - g h| ≤ M) :
    |sSup (f '' Icc (0 : ℝ) 1) - sSup (g '' Icc (0 : ℝ) 1)| ≤ M := by
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  have hbf : BddAbove (f '' Icc (0 : ℝ) 1) := (isCompact_Icc.image hf).bddAbove
  have hbg : BddAbove (g '' Icc (0 : ℝ) 1) := (isCompact_Icc.image hg).bddAbove
  have h1 : sSup (f '' Icc (0 : ℝ) 1) ≤ sSup (g '' Icc (0 : ℝ) 1) + M := by
    apply csSup_le (hne.image f)
    rintro _ ⟨h, hh, rfl⟩
    have hgh : g h ≤ sSup (g '' Icc (0 : ℝ) 1) := le_csSup hbg ⟨h, hh, rfl⟩
    have hd := (abs_le.mp (hM h hh)).2
    linarith
  have h2 : sSup (g '' Icc (0 : ℝ) 1) ≤ sSup (f '' Icc (0 : ℝ) 1) + M := by
    apply csSup_le (hne.image g)
    rintro _ ⟨h, hh, rfl⟩
    have hfh : f h ≤ sSup (f '' Icc (0 : ℝ) 1) := le_csSup hbf ⟨h, hh, rfl⟩
    have hd := (abs_le.mp (hM h hh)).1
    linarith
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma sobolev_sq_le {f f' : ℝ → ℝ} (hf : ∀ t, HasDerivAt f (f' t) t)
    (hfc : Continuous f') {h : ℝ} (hh : h ∈ Icc (0 : ℝ) 1) :
    (f h) ^ 2 ≤ 2 * (f 0) ^ 2 + 2 * ∫ t in (0 : ℝ)..1, (f' t) ^ 2 := by
  have hftc : ∫ t in (0 : ℝ)..h, f' t = f h - f 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hf t) (hfc.intervalIntegrable 0 h)
  let c := ∫ t in (0 : ℝ)..h, f' t
  have hi_sq : IntervalIntegrable (fun t => (f' t) ^ 2) volume 0 h :=
    (hfc.pow 2).intervalIntegrable 0 h
  have hi_lin : IntervalIntegrable (fun t => 2 * c * f' t) volume 0 h :=
    (continuous_const.mul hfc).intervalIntegrable 0 h
  have hi_c : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume 0 h := intervalIntegrable_const
  have hnn : 0 ≤ ∫ t in (0 : ℝ)..h, (f' t - c) ^ 2 :=
    intervalIntegral.integral_nonneg hh.1 fun t _ => sq_nonneg _
  have hexp : ∫ t in (0 : ℝ)..h, (f' t - c) ^ 2 =
      (∫ t in (0 : ℝ)..h, (f' t) ^ 2) - (2 - h) * c ^ 2 := by
    have hpt : (fun t => (f' t - c) ^ 2) = fun t => ((f' t) ^ 2 - 2 * c * f' t) + c ^ 2 := by
      ext t; ring
    rw [hpt, intervalIntegral.integral_add (hi_sq.sub hi_lin) hi_c,
      intervalIntegral.integral_sub hi_sq hi_lin,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero]
    change (∫ t in (0 : ℝ)..h, (f' t) ^ 2) - 2 * c * c + h * c ^ 2 = _
    ring
  have hcs1 : c ^ 2 ≤ ∫ t in (0 : ℝ)..h, (f' t) ^ 2 := by
    have h2mh : 1 ≤ 2 - h := by linarith [hh.2]
    nlinarith [sq_nonneg c]
  have hcs2 : ∫ t in (0 : ℝ)..h, (f' t) ^ 2 ≤ ∫ t in (0 : ℝ)..1, (f' t) ^ 2 := by
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      ((hfc.pow 2).intervalIntegrable (μ := volume) 0 h)
      ((hfc.pow 2).intervalIntegrable (μ := volume) h 1)
    have hrem : 0 ≤ ∫ t in h..1, (f' t) ^ 2 :=
      intervalIntegral.integral_nonneg hh.2 fun t _ => sq_nonneg _
    simp only [Pi.pow_apply] at hadj
    linarith
  have hfh : (f h) ^ 2 ≤ 2 * (f 0) ^ 2 + 2 * (f h - f 0) ^ 2 := by
    nlinarith [sq_nonneg (f 0 - (f h - f 0))]
  have hc_eq : c = f h - f 0 := hftc
  rw [hc_eq] at hcs1
  linarith

-- Universal zero-Fubini orthogonal pair trig-sum L^2 bound (handles t = 0 and ∫_0^1)
private lemma ortho_pair_sum_l2 {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (B : Finset ι)
    (U V : ι → Ω → ℝ) (φ ψ : ι → ℝ → ℝ) (M : ι → ℝ)
    (hUm : ∀ b ∈ B, Measurable (U b)) (hVm : ∀ b ∈ B, Measurable (V b))
    (hU2 : ∀ b ∈ B, Integrable (fun ω => (U b ω) ^ 2) μ)
    (hV2 : ∀ b ∈ B, Integrable (fun ω => (V b ω) ^ 2) μ)
    (hU0 : ∀ b ∈ B, ∫ ω, U b ω ∂μ = 0) (hV0 : ∀ b ∈ B, ∫ ω, V b ω ∂μ = 0)
    (hind : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' →
      IndepFun (fun ω => (U b ω, V b ω)) (fun ω => (U b' ω, V b' ω)) μ)
    (hφc : ∀ b ∈ B, Continuous (φ b)) (hψc : ∀ b ∈ B, Continuous (ψ b))
    (hM : ∀ b ∈ B, ∀ t ∈ Icc (0 : ℝ) 1, (φ b t) ^ 2 + (ψ b t) ^ 2 ≤ M b) :
    Integrable (fun ω => ∫ t in (0 : ℝ)..1, (∑ b ∈ B, (U b ω * φ b t + V b ω * ψ b t)) ^ 2) μ ∧
    ∫ ω, (∫ t in (0 : ℝ)..1, (∑ b ∈ B, (U b ω * φ b t + V b ω * ψ b t)) ^ 2) ∂μ ≤
      ∑ b ∈ B, M b * ∫ ω, ((U b ω) ^ 2 + (V b ω) ^ 2) ∂μ := by
  have hint_prod : ∀ {f g : Ω → ℝ}, Measurable f → Measurable g →
      Integrable (fun ω => (f ω) ^ 2) μ → Integrable (fun ω => (g ω) ^ 2) μ →
      Integrable (fun ω => f ω * g ω) μ := fun {f g} hf hg hf2 hg2 =>
    Integrable.mono' (hf2.add hg2) (hf.mul hg).aestronglyMeasurable (ae_of_all _ fun ω => by
      dsimp only [Pi.add_apply]; rw [Real.norm_eq_abs]
      nlinarith [sq_nonneg (|f ω| - |g ω|), sq_abs (f ω), sq_abs (g ω), abs_mul (f ω) (g ω)])
  have hterm_eq : ∀ ω, ∫ t in (0 : ℝ)..1, (∑ b ∈ B, (U b ω * φ b t + V b ω * ψ b t)) ^ 2 =
      ∑ b ∈ B, ∑ b' ∈ B,
        ((U b ω * U b' ω) * (∫ t in (0 : ℝ)..1, φ b t * φ b' t) +
         (U b ω * V b' ω) * (∫ t in (0 : ℝ)..1, φ b t * ψ b' t) +
         (V b ω * U b' ω) * (∫ t in (0 : ℝ)..1, ψ b t * φ b' t) +
         (V b ω * V b' ω) * (∫ t in (0 : ℝ)..1, ψ b t * ψ b' t)) := fun ω => by
    have hsq : ∀ t, (∑ b ∈ B, (U b ω * φ b t + V b ω * ψ b t)) ^ 2 =
        ∑ b ∈ B, ∑ b' ∈ B,
          ((U b ω * U b' ω) * (φ b t * φ b' t) +
           (U b ω * V b' ω) * (φ b t * ψ b' t) +
           (V b ω * U b' ω) * (ψ b t * φ b' t) +
           (V b ω * V b' ω) * (ψ b t * ψ b' t)) := fun t => by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b' _ => ?_
      ring
    simp_rw [hsq]
    have hc_sum : ∀ b ∈ B, Continuous (fun t => ∑ b' ∈ B,
        ((U b ω * U b' ω) * (φ b t * φ b' t) + (U b ω * V b' ω) * (φ b t * ψ b' t) +
         (V b ω * U b' ω) * (ψ b t * φ b' t) + (V b ω * V b' ω) * (ψ b t * ψ b' t))) :=
      fun b hb => continuous_finsetSum B fun b' hb' =>
        ((((continuous_const.mul ((hφc b hb).mul (hφc b' hb'))).add
          (continuous_const.mul ((hφc b hb).mul (hψc b' hb')))).add
          (continuous_const.mul ((hψc b hb).mul (hφc b' hb')))).add
          (continuous_const.mul ((hψc b hb).mul (hψc b' hb'))))
    rw [intervalIntegral.integral_finsetSum (fun b hb => (hc_sum b hb).intervalIntegrable 0 1)]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [intervalIntegral.integral_finsetSum (fun b' hb' => by
      have hc : Continuous (fun t =>
          (U b ω * U b' ω) * (φ b t * φ b' t) + (U b ω * V b' ω) * (φ b t * ψ b' t) +
          (V b ω * U b' ω) * (ψ b t * φ b' t) + (V b ω * V b' ω) * (ψ b t * ψ b' t)) :=
        ((((continuous_const.mul ((hφc b hb).mul (hφc b' hb'))).add
          (continuous_const.mul ((hφc b hb).mul (hψc b' hb')))).add
          (continuous_const.mul ((hψc b hb).mul (hφc b' hb')))).add
          (continuous_const.mul ((hψc b hb).mul (hψc b' hb'))))
      exact hc.intervalIntegrable 0 1)]
    refine Finset.sum_congr rfl fun b' hb' => ?_
    have i1 : IntervalIntegrable (fun t => (U b ω * U b' ω) * (φ b t * φ b' t)) volume 0 1 :=
      (continuous_const.mul ((hφc b hb).mul (hφc b' hb'))).intervalIntegrable 0 1
    have i2 : IntervalIntegrable (fun t => (U b ω * V b' ω) * (φ b t * ψ b' t)) volume 0 1 :=
      (continuous_const.mul ((hφc b hb).mul (hψc b' hb'))).intervalIntegrable 0 1
    have i3 : IntervalIntegrable (fun t => (V b ω * U b' ω) * (ψ b t * φ b' t)) volume 0 1 :=
      (continuous_const.mul ((hψc b hb).mul (hφc b' hb'))).intervalIntegrable 0 1
    have i4 : IntervalIntegrable (fun t => (V b ω * V b' ω) * (ψ b t * ψ b' t)) volume 0 1 :=
      (continuous_const.mul ((hψc b hb).mul (hψc b' hb'))).intervalIntegrable 0 1
    have i12 : IntervalIntegrable (fun t => (U b ω * U b' ω) * (φ b t * φ b' t) +
        (U b ω * V b' ω) * (φ b t * ψ b' t)) volume 0 1 := i1.add i2
    have i13 : IntervalIntegrable (fun t => (U b ω * U b' ω) * (φ b t * φ b' t) +
        (U b ω * V b' ω) * (φ b t * ψ b' t) +
        (V b ω * U b' ω) * (ψ b t * φ b' t)) volume 0 1 := i12.add i3
    rw [intervalIntegral.integral_add i13 i4,
      intervalIntegral.integral_add i12 i3,
      intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hpair_int : ∀ b ∈ B, ∀ b' ∈ B,
      Integrable (fun ω =>
        (U b ω * U b' ω) * (∫ t in (0 : ℝ)..1, φ b t * φ b' t) +
        (U b ω * V b' ω) * (∫ t in (0 : ℝ)..1, φ b t * ψ b' t) +
        (V b ω * U b' ω) * (∫ t in (0 : ℝ)..1, ψ b t * φ b' t) +
        (V b ω * V b' ω) * (∫ t in (0 : ℝ)..1, ψ b t * ψ b' t)) μ := fun b hb b' hb' =>
    ((((hint_prod (hUm b hb) (hUm b' hb') (hU2 b hb) (hU2 b' hb')).mul_const _).add
      ((hint_prod (hUm b hb) (hVm b' hb') (hU2 b hb) (hV2 b' hb')).mul_const _)).add
      ((hint_prod (hVm b hb) (hUm b' hb') (hV2 b hb) (hU2 b' hb')).mul_const _)).add
      ((hint_prod (hVm b hb) (hVm b' hb') (hV2 b hb) (hV2 b' hb')).mul_const _)
  have hint_total : Integrable (fun ω => ∫ t in (0 : ℝ)..1,
      (∑ b ∈ B, (U b ω * φ b t + V b ω * ψ b t)) ^ 2) μ := by
    simp_rw [hterm_eq]
    exact integrable_finsetSum B fun b hb => integrable_finsetSum B fun b' hb' => hpair_int b hb b' hb'
  refine ⟨hint_total, ?_⟩
  simp_rw [hterm_eq]
  rw [integral_finsetSum B fun b hb => integrable_finsetSum B fun b' hb' => hpair_int b hb b' hb']
  refine Finset.sum_le_sum fun b hb => ?_
  rw [integral_finsetSum B fun b' hb' => hpair_int b hb b' hb']
  have hoff : ∀ b' ∈ B, b ≠ b' →
      ∫ ω, ((U b ω * U b' ω) * (∫ t in (0 : ℝ)..1, φ b t * φ b' t) +
            (U b ω * V b' ω) * (∫ t in (0 : ℝ)..1, φ b t * ψ b' t) +
            (V b ω * U b' ω) * (∫ t in (0 : ℝ)..1, ψ b t * φ b' t) +
            (V b ω * V b' ω) * (∫ t in (0 : ℝ)..1, ψ b t * ψ b' t)) ∂μ = 0 := fun b' hb' hne => by
    have hUU : Integrable (fun ω => (U b ω * U b' ω) * ∫ t in (0 : ℝ)..1, φ b t * φ b' t) μ :=
      (hint_prod (hUm b hb) (hUm b' hb') (hU2 b hb) (hU2 b' hb')).mul_const _
    have hUV : Integrable (fun ω => (U b ω * V b' ω) * ∫ t in (0 : ℝ)..1, φ b t * ψ b' t) μ :=
      (hint_prod (hUm b hb) (hVm b' hb') (hU2 b hb) (hV2 b' hb')).mul_const _
    have hVU : Integrable (fun ω => (V b ω * U b' ω) * ∫ t in (0 : ℝ)..1, ψ b t * φ b' t) μ :=
      (hint_prod (hVm b hb) (hUm b' hb') (hV2 b hb) (hU2 b' hb')).mul_const _
    have hVV : Integrable (fun ω => (V b ω * V b' ω) * ∫ t in (0 : ℝ)..1, ψ b t * ψ b' t) μ :=
      (hint_prod (hVm b hb) (hVm b' hb') (hV2 b hb) (hV2 b' hb')).mul_const _
    have h12 : Integrable (fun ω => (U b ω * U b' ω) * (∫ t in (0 : ℝ)..1, φ b t * φ b' t) +
        (U b ω * V b' ω) * (∫ t in (0 : ℝ)..1, φ b t * ψ b' t)) μ := hUU.add hUV
    have h13 : Integrable (fun ω => (U b ω * U b' ω) * (∫ t in (0 : ℝ)..1, φ b t * φ b' t) +
        (U b ω * V b' ω) * (∫ t in (0 : ℝ)..1, φ b t * ψ b' t) +
        (V b ω * U b' ω) * (∫ t in (0 : ℝ)..1, ψ b t * φ b' t)) μ := h12.add hVU
    rw [integral_add h13 hVV, integral_add h12 hVU, integral_add hUU hUV,
      integral_mul_const, integral_mul_const, integral_mul_const, integral_mul_const]
    have hi := hind b hb b' hb' hne
    have hi1 : IndepFun (U b) (U b') μ := hi.comp measurable_fst measurable_fst
    have hi2 : IndepFun (U b) (V b') μ := hi.comp measurable_fst measurable_snd
    have hi3 : IndepFun (V b) (U b') μ := hi.comp measurable_snd measurable_fst
    have hi4 : IndepFun (V b) (V b') μ := hi.comp measurable_snd measurable_snd
    have h1 : ∫ ω, U b ω * U b' ω ∂μ = 0 := by
      rw [hi1.integral_fun_mul_eq_mul_integral
        (hUm b hb).aestronglyMeasurable (hUm b' hb').aestronglyMeasurable, hU0 b hb, zero_mul]
    have h2 : ∫ ω, U b ω * V b' ω ∂μ = 0 := by
      rw [hi2.integral_fun_mul_eq_mul_integral
        (hUm b hb).aestronglyMeasurable (hVm b' hb').aestronglyMeasurable, hU0 b hb, zero_mul]
    have h3 : ∫ ω, V b ω * U b' ω ∂μ = 0 := by
      rw [hi3.integral_fun_mul_eq_mul_integral
        (hVm b hb).aestronglyMeasurable (hUm b' hb').aestronglyMeasurable, hV0 b hb, zero_mul]
    have h4 : ∫ ω, V b ω * V b' ω ∂μ = 0 := by
      rw [hi4.integral_fun_mul_eq_mul_integral
        (hVm b hb).aestronglyMeasurable (hVm b' hb').aestronglyMeasurable, hV0 b hb, zero_mul]
    rw [h1, h2, h3, h4]; ring
  rw [Finset.sum_eq_single b (fun b' hb' hne => hoff b' hb' hne.symm) (fun h => False.elim (h hb))]
  have hdiag : ∀ ω,
      (U b ω * U b ω) * (∫ t in (0 : ℝ)..1, φ b t * φ b t) +
      (U b ω * V b ω) * (∫ t in (0 : ℝ)..1, φ b t * ψ b t) +
      (V b ω * U b ω) * (∫ t in (0 : ℝ)..1, ψ b t * φ b t) +
      (V b ω * V b ω) * (∫ t in (0 : ℝ)..1, ψ b t * ψ b t) =
      ∫ t in (0 : ℝ)..1, (U b ω * φ b t + V b ω * ψ b t) ^ 2 := fun ω => by
    have hpt : (fun t => (U b ω * φ b t + V b ω * ψ b t) ^ 2) = fun t =>
        ((U b ω * U b ω) * (φ b t * φ b t) + (U b ω * V b ω) * (φ b t * ψ b t) +
         (V b ω * U b ω) * (ψ b t * φ b t)) + (V b ω * V b ω) * (ψ b t * ψ b t) := by ext t; ring
    have i1 : IntervalIntegrable (fun t => (U b ω * U b ω) * (φ b t * φ b t)) volume 0 1 :=
      (continuous_const.mul ((hφc b hb).mul (hφc b hb))).intervalIntegrable 0 1
    have i2 : IntervalIntegrable (fun t => (U b ω * V b ω) * (φ b t * ψ b t)) volume 0 1 :=
      (continuous_const.mul ((hφc b hb).mul (hψc b hb))).intervalIntegrable 0 1
    have i3 : IntervalIntegrable (fun t => (V b ω * U b ω) * (ψ b t * φ b t)) volume 0 1 :=
      (continuous_const.mul ((hψc b hb).mul (hφc b hb))).intervalIntegrable 0 1
    have i4 : IntervalIntegrable (fun t => (V b ω * V b ω) * (ψ b t * ψ b t)) volume 0 1 :=
      (continuous_const.mul ((hψc b hb).mul (hψc b hb))).intervalIntegrable 0 1
    have i12 : IntervalIntegrable (fun t => (U b ω * U b ω) * (φ b t * φ b t) +
        (U b ω * V b ω) * (φ b t * ψ b t)) volume 0 1 := i1.add i2
    have i13 : IntervalIntegrable (fun t => (U b ω * U b ω) * (φ b t * φ b t) +
        (U b ω * V b ω) * (φ b t * ψ b t) +
        (V b ω * U b ω) * (ψ b t * φ b t)) volume 0 1 := i12.add i3
    rw [hpt, intervalIntegral.integral_add i13 i4,
      intervalIntegral.integral_add i12 i3, intervalIntegral.integral_add i1 i2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hdiag_le : ∀ ω, ∫ t in (0 : ℝ)..1, (U b ω * φ b t + V b ω * ψ b t) ^ 2 ≤
      M b * ((U b ω) ^ 2 + (V b ω) ^ 2) := fun ω => by
    calc ∫ t in (0 : ℝ)..1, (U b ω * φ b t + V b ω * ψ b t) ^ 2
        ≤ ∫ _t in (0 : ℝ)..1, M b * ((U b ω) ^ 2 + (V b ω) ^ 2) := by
          refine intervalIntegral.integral_mono_on zero_le_one
            (((continuous_const.mul (hφc b hb)).add (continuous_const.mul (hψc b hb))).pow 2 |>.intervalIntegrable 0 1)
            intervalIntegrable_const fun t ht => ?_
          have hcs : (U b ω * φ b t + V b ω * ψ b t) ^ 2 ≤
              ((U b ω) ^ 2 + (V b ω) ^ 2) * ((φ b t) ^ 2 + (ψ b t) ^ 2) := by
            nlinarith [sq_nonneg (U b ω * ψ b t - V b ω * φ b t)]
          have hMt := hM b hb t ht
          nlinarith [sq_nonneg (U b ω), sq_nonneg (V b ω)]
      _ = M b * ((U b ω) ^ 2 + (V b ω) ^ 2) := by simp
  have hmono := integral_mono (hpair_int b hb b hb) (((hU2 b hb).add (hV2 b hb)).const_mul (M b))
    (fun ω => by rw [hdiag ω]; exact hdiag_le ω)
  rwa [integral_const_mul] at hmono

private lemma ortho_pair_sum_l2_const {ι Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (B : Finset ι)
    (U V : ι → Ω → ℝ) (c d : ι → ℝ)
    (hUm : ∀ b ∈ B, Measurable (U b)) (hVm : ∀ b ∈ B, Measurable (V b))
    (hU2 : ∀ b ∈ B, Integrable (fun ω => (U b ω) ^ 2) μ)
    (hV2 : ∀ b ∈ B, Integrable (fun ω => (V b ω) ^ 2) μ)
    (hU0 : ∀ b ∈ B, ∫ ω, U b ω ∂μ = 0) (hV0 : ∀ b ∈ B, ∫ ω, V b ω ∂μ = 0)
    (hind : ∀ b ∈ B, ∀ b' ∈ B, b ≠ b' →
      IndepFun (fun ω => (U b ω, V b ω)) (fun ω => (U b' ω, V b' ω)) μ) :
    Integrable (fun ω => (∑ b ∈ B, (U b ω * c b + V b ω * d b)) ^ 2) μ ∧
    ∫ ω, (∑ b ∈ B, (U b ω * c b + V b ω * d b)) ^ 2 ∂μ ≤
      ∑ b ∈ B, ((c b) ^ 2 + (d b) ^ 2) * ∫ ω, ((U b ω) ^ 2 + (V b ω) ^ 2) ∂μ := by
  have h := ortho_pair_sum_l2 B U V (fun b _ => c b) (fun b _ => d b) (fun b => (c b) ^ 2 + (d b) ^ 2)
    hUm hVm hU2 hV2 hU0 hV0 hind (fun _ _ => continuous_const) (fun _ _ => continuous_const)
    (fun _ _ _ _ => le_rfl)
  simpa only [intervalIntegral.integral_const, sub_zero, one_smul] using h

-- Section 5.2: Moments of individual thetaGlobal and gGlobal terms

private lemma theta_term_moments (p : ℕ) (_hp : 1 ≤ p) :
    Integrable (fun ω => (Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ)) ^ 2) globalMeasure ∧
    Integrable (fun ω => (Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ)) ^ 2) globalMeasure ∧
    ∫ ω, Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) ∂globalMeasure = 0 ∧
    ∫ ω, Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) ∂globalMeasure = 0 ∧
    ∫ ω, ((Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ)) ^ 2 +
      (Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ)) ^ 2) ∂globalMeasure = 1 / (p : ℝ) := by
  have hmp : MeasurePreserving (thetaGlobal p) globalMeasure unif2pi :=
    ⟨measurable_thetaGlobal p, thetaGlobal_law p⟩
  have hi1 : Integrable (fun ω => (Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ)) ^ 2) globalMeasure :=
    Integrable.of_bound ((Real.continuous_cos.measurable.comp (measurable_thetaGlobal p)).div_const _ |>.pow_const 2).aestronglyMeasurable
      (1 / (p : ℝ)) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), div_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
        exact div_le_div_of_nonneg_right
          (by nlinarith [Real.cos_sq_add_sin_sq (thetaGlobal p ω), sq_nonneg (Real.sin (thetaGlobal p ω))])
          (Nat.cast_nonneg p))
  have hi2 : Integrable (fun ω => (Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ)) ^ 2) globalMeasure :=
    Integrable.of_bound ((Real.continuous_sin.measurable.comp (measurable_thetaGlobal p)).div_const _ |>.pow_const 2).aestronglyMeasurable
      (1 / (p : ℝ)) (ae_of_all _ fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), div_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
        exact div_le_div_of_nonneg_right
          (by nlinarith [Real.cos_sq_add_sin_sq (thetaGlobal p ω), sq_nonneg (Real.cos (thetaGlobal p ω))])
          (Nat.cast_nonneg p))
  have hm1 : ∫ ω, Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) ∂globalMeasure = 0 := by
    rw [integral_div, mp_integral_comp hmp (g := Real.cos) (by fun_prop), integral_cos_unif2pi, zero_div]
  have hm2 : ∫ ω, Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) ∂globalMeasure = 0 := by
    rw [integral_div, mp_integral_comp hmp (g := Real.sin) (by fun_prop), integral_sin_unif2pi, zero_div]
  have hsq : ∫ ω, ((Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ)) ^ 2 +
      (Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ)) ^ 2) ∂globalMeasure = 1 / (p : ℝ) := by
    have hpt : ∀ ω, (Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ)) ^ 2 +
        (Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ)) ^ 2 = 1 / (p : ℝ) := fun ω => by
      rw [div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg p), ← add_div, Real.cos_sq_add_sin_sq]
    simp_rw [hpt]; simp
  exact ⟨hi1, hi2, hm1, hm2, hsq⟩

private lemma gaussian_std_moments :
    Integrable (fun x : ℝ => x) (gaussianReal 0 1) ∧
    Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) ∧
    ∫ x : ℝ, x ∂(gaussianReal 0 1) = 0 ∧
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
  have hint1 : Integrable (fun x : ℝ => x) (gaussianReal 0 1) :=
    (IsGaussian.memLp_id (gaussianReal 0 1) 1 (by norm_num)).integrable le_rfl
  have hint2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (IsGaussian.memLp_two_id (μ := gaussianReal 0 1)).integrable_sq
  have hmean : ∫ x : ℝ, x ∂(gaussianReal 0 1) = 0 := by simp [integral_id_gaussianReal]
  have hvar : ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have h : variance (id : ℝ → ℝ) (gaussianReal 0 1) = ((1 : ℝ≥0) : ℝ) :=
      variance_fun_id_gaussianReal (μ := 0) (v := (1 : ℝ≥0))
    rw [variance_eq_sub (IsGaussian.memLp_two_id (μ := gaussianReal 0 1))] at h
    simp only [Pi.pow_apply, id_eq] at h
    rw [hmean] at h
    simpa using h
  exact ⟨hint1, hint2, hmean, hvar⟩

private lemma gauss_term_moments (p : ℕ) (hp : 1 ≤ p) :
    Integrable (fun ω => (gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ))) ^ 2) globalMeasure ∧
    Integrable (fun ω => (gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ))) ^ 2) globalMeasure ∧
    ∫ ω, gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ)) ∂globalMeasure = 0 ∧
    ∫ ω, gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ)) ∂globalMeasure = 0 ∧
    ∫ ω, ((gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ))) ^ 2 +
      (gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ))) ^ 2) ∂globalMeasure = 1 / (p : ℝ) := by
  have hgm := gaussian_std_moments
  have hmp0 : MeasurePreserving (gGlobal (false, p)) globalMeasure (gaussianReal 0 1) :=
    ⟨measurable_gGlobal (false, p), gGlobal_law (false, p)⟩
  have hmp1 : MeasurePreserving (gGlobal (true, p)) globalMeasure (gaussianReal 0 1) :=
    ⟨measurable_gGlobal (true, p), gGlobal_law (true, p)⟩
  have hsq2p : (Real.sqrt (2 * (p : ℝ))) ^ 2 = 2 * (p : ℝ) := Real.sq_sqrt (by positivity)
  have hi0 : Integrable (fun ω => (gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ))) ^ 2) globalMeasure := by
    have heq : (fun ω => (gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ))) ^ 2) =
        fun ω => (gGlobal (false, p) ω) ^ 2 / (2 * (p : ℝ)) := by ext ω; rw [div_pow, hsq2p]
    rw [heq]; exact (hmp0.integrable_comp_of_integrable hgm.2.1).div_const _
  have hi1 : Integrable (fun ω => (gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ))) ^ 2) globalMeasure := by
    have heq : (fun ω => (gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ))) ^ 2) =
        fun ω => (gGlobal (true, p) ω) ^ 2 / (2 * (p : ℝ)) := by ext ω; rw [div_pow, hsq2p]
    rw [heq]; exact (hmp1.integrable_comp_of_integrable hgm.2.1).div_const _
  have hm0 : ∫ ω, gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ)) ∂globalMeasure = 0 := by
    rw [integral_div, mp_integral_comp hmp0 (g := fun x => x) (by fun_prop), hgm.2.2.1, zero_div]
  have hm1 : ∫ ω, gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ)) ∂globalMeasure = 0 := by
    rw [integral_div, mp_integral_comp hmp1 (g := fun x => x) (by fun_prop), hgm.2.2.1, zero_div]
  have hsq : ∫ ω, ((gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ))) ^ 2 +
      (gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ))) ^ 2) ∂globalMeasure = 1 / (p : ℝ) := by
    rw [integral_add hi0 hi1]
    have h0 : ∫ ω, (gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ))) ^ 2 ∂globalMeasure =
        1 / (2 * (p : ℝ)) := by
      have heq : (fun ω => (gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ))) ^ 2) =
          fun ω => (gGlobal (false, p) ω) ^ 2 / (2 * (p : ℝ)) := by ext ω; rw [div_pow, hsq2p]
      rw [heq, integral_div, mp_integral_comp hmp0 (g := fun x => x ^ 2) (by fun_prop), hgm.2.2.2]
    have h1 : ∫ ω, (gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ))) ^ 2 ∂globalMeasure =
        1 / (2 * (p : ℝ)) := by
      have heq : (fun ω => (gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ))) ^ 2) =
          fun ω => (gGlobal (true, p) ω) ^ 2 / (2 * (p : ℝ)) := by ext ω; rw [div_pow, hsq2p]
      rw [heq, integral_div, mp_integral_comp hmp1 (g := fun x => x ^ 2) (by fun_prop), hgm.2.2.2]
    rw [h0, h1]; ring
  exact ⟨hi0, hi1, hm0, hm1, hsq⟩

private lemma theta_pair_indep {p q : ℕ} (hpq : p ≠ q) :
    IndepFun (fun ω => (Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ),
        Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ)))
      (fun ω => (Real.cos (thetaGlobal q ω) / Real.sqrt (q : ℝ),
        Real.sin (thetaGlobal q ω) / Real.sqrt (q : ℝ))) globalMeasure :=
  (thetaGlobal_iIndepFun.indepFun hpq).comp
    ((Real.continuous_cos.measurable.div_const _).prodMk (Real.continuous_sin.measurable.div_const _))
    ((Real.continuous_cos.measurable.div_const _).prodMk (Real.continuous_sin.measurable.div_const _))

private lemma indep_bool_pairs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Bool × ℕ → Ω → ℝ} (hg : iIndepFun g μ) (hm : ∀ i, Measurable (g i))
    {p q : ℕ} (hpq : p ≠ q) :
    IndepFun (fun ω => (g (false, p) ω, g (true, p) ω))
      (fun ω => (g (false, q) ω, g (true, q) ω)) μ := by
  let S1 : Finset (Bool × ℕ) := {(false, p), (true, p)}
  let S2 : Finset (Bool × ℕ) := {(false, q), (true, q)}
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [S1, S2, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl <;> rcases hx2 with h | h <;>
      exact hpq (congrArg Prod.snd h)
  have hind := hg.indepFun_finset S1 S2 hdisj hm
  let e1 : (S1 → ℝ) → ℝ × ℝ := fun v =>
    (v ⟨(false, p), Finset.mem_insert_self _ _⟩,
     v ⟨(true, p), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
  let e2 : (S2 → ℝ) → ℝ × ℝ := fun v =>
    (v ⟨(false, q), Finset.mem_insert_self _ _⟩,
     v ⟨(true, q), Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩)
  have he1 : Measurable e1 := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  have he2 : Measurable e2 := (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  exact hind.comp he1 he2

private lemma gauss_pair_indep {p q : ℕ} (hpq : p ≠ q) :
    IndepFun (fun ω => (gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ)),
        gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ))))
      (fun ω => (gGlobal (false, q) ω / Real.sqrt (2 * (q : ℝ)),
        gGlobal (true, q) ω / Real.sqrt (2 * (q : ℝ)))) globalMeasure :=
  (indep_bool_pairs gGlobal_iIndepFun measurable_gGlobal hpq).comp
    ((measurable_fst.div_const _).prodMk (measurable_snd.div_const _))
    ((measurable_fst.div_const _).prodMk (measurable_snd.div_const _))

-- Section 5.3: Six-term decomposition of X_T - Y_T and uniform L^2 bound

private noncomputable def fullBlocks (N : ℕ) : Finset (ℕ × ℕ) :=
  if 3 ≤ N then
    ((Finset.Ico 1 (blockK N + 1)).biUnion fun k =>
      (Finset.range (k ^ 3)).image fun j => (k, j)).filter
        (fun kj => keyLt kj (blockKey N))
  else ∅

private lemma fullPrimes_eq_biUnion (N : ℕ) :
    ((Finset.range (N + 1)).filter Nat.Prime).filter
      (fun p => 3 ≤ p ∧ keyLt (blockKey p) (blockKey N)) =
    (fullBlocks N).biUnion (fun kj => blockMembers (Sum.inr kj)) := by
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_biUnion, fullBlocks]
  constructor
  · rintro ⟨⟨hpN, hpr⟩, hp3, hlt⟩
    have hN3 : 3 ≤ N := by omega
    rw [if_pos hN3]
    refine ⟨blockKey p, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_image,
        Finset.mem_range]
      refine ⟨⟨blockK p, ⟨blockK_ge_one hp3, Nat.lt_succ_of_le (blockKey_mono_le hp3 (by omega)).1⟩,
        blockJ p, blockJ_lt hp3, rfl⟩, hlt⟩
    · exact (mem_blockMembers_iff (Sum.inr (blockKey p)) p).mpr (by unfold owner; rw [if_pos ⟨hpr, hp3⟩])
  · intro ⟨kj, hkj, hp⟩
    by_cases hN3 : 3 ≤ N
    · rw [if_pos hN3] at hkj
      simp only [Finset.mem_filter] at hkj
      have ⟨hpr, hp3, hkey⟩ := block_elem_prime_ge_three ⟨p, hp⟩
      have hlt : keyLt (blockKey p) (blockKey N) := by rw [hkey]; exact hkj.2
      have hpltN : p < N := lt_of_keyLt hp3 hN3 hlt
      exact ⟨⟨by omega, hpr⟩, hp3, hlt⟩
    · rw [if_neg hN3] at hkj
      exact False.elim (Finset.notMem_empty _ hkj)

private lemma blockMembers_pairwiseDisjoint (S : Finset (ℕ × ℕ)) :
    (S : Set (ℕ × ℕ)).PairwiseDisjoint (fun kj => blockMembers (Sum.inr kj)) := by
  intro kj1 _ kj2 _ hne
  dsimp only [Function.onFun]; rw [Finset.disjoint_left]
  intro p hp1 hp2
  have h1 := (block_elem_prime_ge_three ⟨p, hp1⟩).2.2
  have h2 := (block_elem_prime_ge_three ⟨p, hp2⟩).2.2
  exact hne (h1.symm.trans h2)

-- Uniform bound on the Δ_T (block coupling) term
private lemma delta_term_l2_bound (N : ℕ) :
    let B := (fullBlocks N).filter (fun kj => isCoupledBlock (Sum.inr kj) = true)
    let f : ℝ → GlobalSpace → ℝ := fun h ω =>
      ∑ kj ∈ B, (((ZLocal (Sum.inr kj) (ω (Sum.inr kj))).1 - (WLocal (Sum.inr kj) (ω (Sum.inr kj))).1) *
          Real.cos (h * anchor kj.1 kj.2) +
        ((ZLocal (Sum.inr kj) (ω (Sum.inr kj))).2 - (WLocal (Sum.inr kj) (ω (Sum.inr kj))).2) *
          Real.sin (h * anchor kj.1 kj.2))
    let f' : ℝ → GlobalSpace → ℝ := fun h ω =>
      ∑ kj ∈ B, (((ZLocal (Sum.inr kj) (ω (Sum.inr kj))).1 - (WLocal (Sum.inr kj) (ω (Sum.inr kj))).1) *
          (-anchor kj.1 kj.2 * Real.sin (h * anchor kj.1 kj.2)) +
        ((ZLocal (Sum.inr kj) (ω (Sum.inr kj))).2 - (WLocal (Sum.inr kj) (ω (Sum.inr kj))).2) *
          (anchor kj.1 kj.2 * Real.cos (h * anchor kj.1 kj.2)))
    Integrable (fun ω => (f 0 ω) ^ 2 + ∫ t in (0 : ℝ)..1, (f' t ω) ^ 2) globalMeasure ∧
    ∫ ω, ((f 0 ω) ^ 2 + ∫ t in (0 : ℝ)..1, (f' t ω) ^ 2) ∂globalMeasure ≤ (10 ^ 21 : ℝ) := by
  intro B f f'
  let U : ℕ × ℕ → GlobalSpace → ℝ := fun kj ω =>
    (ZLocal (Sum.inr kj) (ω (Sum.inr kj))).1 - (WLocal (Sum.inr kj) (ω (Sum.inr kj))).1
  let V : ℕ × ℕ → GlobalSpace → ℝ := fun kj ω =>
    (ZLocal (Sum.inr kj) (ω (Sum.inr kj))).2 - (WLocal (Sum.inr kj) (ω (Sum.inr kj))).2
  have hUm : ∀ kj ∈ B, Measurable (U kj) := fun kj _ =>
    ((measurable_fst.comp (measurable_ZLocal _)).sub (measurable_fst.comp (measurable_WLocal _))).comp
      (measurable_pi_apply _)
  have hVm : ∀ kj ∈ B, Measurable (V kj) := fun kj _ =>
    ((measurable_snd.comp (measurable_ZLocal _)).sub (measurable_snd.comp (measurable_WLocal _))).comp
      (measurable_pi_apply _)
  have hcoup : ∀ kj ∈ B,
      Integrable (fun ω => (U kj ω) ^ 2) globalMeasure ∧
      Integrable (fun ω => (V kj ω) ^ 2) globalMeasure ∧
      ∫ ω, U kj ω ∂globalMeasure = 0 ∧
      ∫ ω, V kj ω ∂globalMeasure = 0 ∧
      ∫ ω, ((U kj ω) ^ 2 + (V kj ω) ^ 2) ∂globalMeasure ≤
        54 * Real.exp (-(kj.1 : ℝ) / 2) +
          2 * 10 ^ 5 * blockVar (Sum.inr kj) * Real.exp (-(kj.1 : ℝ) / 640) := fun kj hkj => by
    have hb : isCoupledBlock (Sum.inr kj) = true := (Finset.mem_filter.mp hkj).2
    have hbl := block_coupling_l2_bound kj.1 kj.2 hb
    have hmz := ZLocal_sub_WLocal_mean_zero hb hbl.1
    have hmp : MeasurePreserving (fun ω : GlobalSpace => ω (Sum.inr kj)) globalMeasure (blockMeasure (Sum.inr kj)) :=
      measurePreserving_eval_infinitePi blockMeasure (Sum.inr kj)
    refine ⟨hmp.integrable_comp_of_integrable hmz.1, hmp.integrable_comp_of_integrable hmz.2.1, ?_, ?_, ?_⟩
    · dsimp only [U]
      rw [mp_integral_comp hmp (g := fun x => (ZLocal (Sum.inr kj) x).1 - (WLocal (Sum.inr kj) x).1)
        ((measurable_fst.comp (measurable_ZLocal _)).sub (measurable_fst.comp (measurable_WLocal _))).aestronglyMeasurable]
      exact hmz.2.2.1
    · dsimp only [V]
      rw [mp_integral_comp hmp (g := fun x => (ZLocal (Sum.inr kj) x).2 - (WLocal (Sum.inr kj) x).2)
        ((measurable_snd.comp (measurable_ZLocal _)).sub (measurable_snd.comp (measurable_WLocal _))).aestronglyMeasurable]
      exact hmz.2.2.2
    · dsimp only [U, V]
      rw [mp_integral_comp hmp
        (g := fun x => ((ZLocal (Sum.inr kj) x).1 - (WLocal (Sum.inr kj) x).1) ^ 2 +
          ((ZLocal (Sum.inr kj) x).2 - (WLocal (Sum.inr kj) x).2) ^ 2)
        ((((measurable_fst.comp (measurable_ZLocal _)).sub (measurable_fst.comp (measurable_WLocal _))).pow_const 2).add
         (((measurable_snd.comp (measurable_ZLocal _)).sub (measurable_snd.comp (measurable_WLocal _))).pow_const 2)).aestronglyMeasurable]
      exact hbl.2
  have hind : ∀ kj ∈ B, ∀ kj' ∈ B, kj ≠ kj' →
      IndepFun (fun ω => (U kj ω, V kj ω)) (fun ω => (U kj' ω, V kj' ω)) globalMeasure := fun kj _ kj' _ hne => by
    have hall := iIndepFun_infinitePi (P := blockMeasure) (X := fun (_ : BlockId) x => x) (fun _ => measurable_id)
    have h1 := hall.indepFun (show (Sum.inr kj : BlockId) ≠ Sum.inr kj' from fun h => hne (Sum.inr.inj h))
    exact h1.comp
      (((measurable_fst.comp (measurable_ZLocal _)).sub (measurable_fst.comp (measurable_WLocal _))).prodMk
       ((measurable_snd.comp (measurable_ZLocal _)).sub (measurable_snd.comp (measurable_WLocal _))))
      (((measurable_fst.comp (measurable_ZLocal _)).sub (measurable_fst.comp (measurable_WLocal _))).prodMk
       ((measurable_snd.comp (measurable_ZLocal _)).sub (measurable_snd.comp (measurable_WLocal _))))
  have h0 := ortho_pair_sum_l2_const B U V (fun _ => 1) (fun _ => 0) hUm hVm
    (fun kj h => (hcoup kj h).1) (fun kj h => (hcoup kj h).2.1)
    (fun kj h => (hcoup kj h).2.2.1) (fun kj h => (hcoup kj h).2.2.2.1) hind
  have hd := ortho_pair_sum_l2 B U V
    (fun kj t => -anchor kj.1 kj.2 * Real.sin (t * anchor kj.1 kj.2))
    (fun kj t => anchor kj.1 kj.2 * Real.cos (t * anchor kj.1 kj.2))
    (fun kj => (anchor kj.1 kj.2) ^ 2)
    hUm hVm (fun kj h => (hcoup kj h).1) (fun kj h => (hcoup kj h).2.1)
    (fun kj h => (hcoup kj h).2.2.1) (fun kj h => (hcoup kj h).2.2.2.1) hind
    (fun _ _ => by fun_prop) (fun _ _ => by fun_prop)
    (fun kj _ t _ => by
      have hsq : (-anchor kj.1 kj.2 * Real.sin (t * anchor kj.1 kj.2)) ^ 2 +
          (anchor kj.1 kj.2 * Real.cos (t * anchor kj.1 kj.2)) ^ 2 = (anchor kj.1 kj.2) ^ 2 := by
        nlinarith [Real.cos_sq_add_sin_sq (t * anchor kj.1 kj.2)]
      exact hsq.le)
  have hf0_eq : (fun ω => (f 0 ω) ^ 2) = fun ω => (∑ kj ∈ B, (U kj ω * 1 + V kj ω * 0)) ^ 2 := by
    ext ω; dsimp only [f, U, V]; simp
  have hf0_int : Integrable (fun ω => (f 0 ω) ^ 2) globalMeasure := by rw [hf0_eq]; exact h0.1
  refine ⟨hf0_int.add hd.1, ?_⟩
  rw [integral_add hf0_int hd.1, hf0_eq]
  have hsum_le : ∫ ω, (∑ kj ∈ B, (U kj ω * 1 + V kj ω * 0)) ^ 2 ∂globalMeasure +
      ∫ ω, (∫ t in (0 : ℝ)..1, (f' t ω) ^ 2) ∂globalMeasure ≤
      ∑ kj ∈ B, (1 + (anchor kj.1 kj.2) ^ 2) *
        (54 * Real.exp (-(kj.1 : ℝ) / 2) +
          2 * 10 ^ 5 * blockVar (Sum.inr kj) * Real.exp (-(kj.1 : ℝ) / 640)) := by
    calc _ ≤ (∑ kj ∈ B, ((1 : ℝ) ^ 2 + (0 : ℝ) ^ 2) * ∫ ω, ((U kj ω) ^ 2 + (V kj ω) ^ 2) ∂globalMeasure) +
          (∑ kj ∈ B, (anchor kj.1 kj.2) ^ 2 * ∫ ω, ((U kj ω) ^ 2 + (V kj ω) ^ 2) ∂globalMeasure) :=
          add_le_add h0.2 hd.2
      _ = ∑ kj ∈ B, (1 + (anchor kj.1 kj.2) ^ 2) * ∫ ω, ((U kj ω) ^ 2 + (V kj ω) ^ 2) ∂globalMeasure := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun kj _ => by ring
      _ ≤ _ := Finset.sum_le_sum fun kj hkj =>
          mul_le_mul_of_nonneg_left (hcoup kj hkj).2.2.2.2 (by positivity)
  -- Bound the deterministic sum over kj ∈ B uniformly in N
  have hdet : ∑ kj ∈ B, (1 + (anchor kj.1 kj.2) ^ 2) *
      (54 * Real.exp (-(kj.1 : ℝ) / 2) +
        2 * 10 ^ 5 * blockVar (Sum.inr kj) * Real.exp (-(kj.1 : ℝ) / 640)) ≤ (10 ^ 21 : ℝ) := by
    by_cases hN3 : 3 ≤ N
    · let Kset := Finset.Ico 1 (blockK N + 1)
      let allKJ := Kset.biUnion fun k => (Finset.range (k ^ 3)).image fun j => (k, j)
      have hB_sub : B ⊆ allKJ := fun kj hkj => by
        have h1 := (Finset.mem_filter.mp hkj).1
        unfold fullBlocks at h1; rw [if_pos hN3] at h1
        exact (Finset.mem_filter.mp h1).1
      have hdisj_k : (Kset : Set ℕ).PairwiseDisjoint (fun k => (Finset.range (k ^ 3)).image fun j => (k, j)) := by
        intro k1 _ k2 _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro kj h1 h2
        simp only [Finset.mem_image] at h1 h2
        obtain ⟨_, _, rfl⟩ := h1
        obtain ⟨_, _, h2'⟩ := h2
        exact hne (congrArg Prod.fst h2').symm
      calc ∑ kj ∈ B, (1 + (anchor kj.1 kj.2) ^ 2) *
            (54 * Real.exp (-(kj.1 : ℝ) / 2) +
              2 * 10 ^ 5 * blockVar (Sum.inr kj) * Real.exp (-(kj.1 : ℝ) / 640))
          ≤ ∑ kj ∈ allKJ, (1 + (anchor kj.1 kj.2) ^ 2) *
            (54 * Real.exp (-(kj.1 : ℝ) / 2) +
              2 * 10 ^ 5 * blockVar (Sum.inr kj) * Real.exp (-(kj.1 : ℝ) / 640)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hB_sub fun kj _ _ => by
              have hv : 0 ≤ blockVar (Sum.inr kj) := Finset.sum_nonneg fun _ _ => by positivity
              positivity
        _ = ∑ k ∈ Kset, ∑ j ∈ Finset.range (k ^ 3),
            (1 + (anchor k j) ^ 2) *
              (54 * Real.exp (-(k : ℝ) / 2) +
                2 * 10 ^ 5 * blockVar (Sum.inr (k, j)) * Real.exp (-(k : ℝ) / 640)) := by
            rw [Finset.sum_biUnion hdisj_k]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.sum_image (fun j1 _ j2 _ h => congrArg Prod.snd h)]
        _ ≤ ∑ k ∈ Kset, (5 * (10 ^ 20 : ℝ)) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
            refine Finset.sum_le_sum fun k hk => ?_
            have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
            have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
            have hanch : ∀ j ∈ Finset.range (k ^ 3), 1 + (anchor k j) ^ 2 ≤ 5 * (k : ℝ) ^ 2 := fun j hj => by
              have hjlt : (j : ℝ) < (k : ℝ) ^ 3 := by
                have := Finset.mem_range.mp hj; exact_mod_cast this
              have hdiv : (j : ℝ) / (k : ℝ) ^ 3 ≤ 1 := (div_le_one (by positivity)).mpr hjlt.le
              have ha0 : 0 ≤ anchor k j := by unfold anchor; positivity
              have ha1 : anchor k j ≤ (k : ℝ) + 1 := by unfold anchor; linarith
              nlinarith
            have hsum_v : ∑ j ∈ Finset.range (k ^ 3), blockVar (Sum.inr (k, j)) ≤ 4 := by
              have hrew : ∀ j ∈ Finset.range (k ^ 3), blockVar (Sum.inr (k, j)) =
                  ∑ p ∈ blockMembers (Sum.inr (k, j)), (1 : ℝ) / (p : ℝ) := fun j _ => by
                unfold blockVar
                exact Finset.sum_coe_sort (blockMembers (Sum.inr (k, j))) (fun p => (1 : ℝ) / (p : ℝ))
              rw [Finset.sum_congr rfl hrew]
              have hdj : (Finset.range (k ^ 3) : Set ℕ).PairwiseDisjoint (fun j => blockMembers (Sum.inr (k, j))) := by
                intro j1 _ j2 _ hne
                dsimp only [Function.onFun]; rw [Finset.disjoint_left]
                intro p hp1 hp2
                have h1 := congrArg Prod.snd (block_elem_prime_ge_three ⟨p, hp1⟩).2.2
                have h2 := congrArg Prod.snd (block_elem_prime_ge_three ⟨p, hp2⟩).2.2
                exact hne (h1.symm.trans h2)
              rw [← Finset.sum_biUnion hdj]
              have hsub : (Finset.range (k ^ 3)).biUnion (fun j => blockMembers (Sum.inr (k, j))) ⊆
                  (Finset.range (3 ^ (k + 1))).filter (fun p => p.Prime ∧ 3 ≤ p ∧ blockK p = k) := by
                intro p hp
                simp only [Finset.mem_biUnion, Finset.mem_range] at hp
                obtain ⟨j, _, hpm⟩ := hp
                unfold blockMembers at hpm
                simp only [Finset.mem_filter, Finset.mem_range] at hpm ⊢
                exact ⟨hpm.1, hpm.2.1, hpm.2.2.1, congrArg Prod.fst hpm.2.2.2⟩
              exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
                (dyadic_prime_var_le hk1)
            have hinner : ∑ j ∈ Finset.range (k ^ 3), (1 + (anchor k j) ^ 2) *
                (54 * Real.exp (-(k : ℝ) / 2) +
                  2 * 10 ^ 5 * blockVar (Sum.inr (k, j)) * Real.exp (-(k : ℝ) / 640)) ≤
                270 * (k : ℝ) ^ 5 * Real.exp (-(1 / 2 : ℝ) * (k : ℝ)) +
                4 * 10 ^ 6 * (k : ℝ) ^ 2 * Real.exp (-(1 / 640 : ℝ) * (k : ℝ)) := by
              calc ∑ j ∈ Finset.range (k ^ 3), (1 + (anchor k j) ^ 2) *
                    (54 * Real.exp (-(k : ℝ) / 2) +
                      2 * 10 ^ 5 * blockVar (Sum.inr (k, j)) * Real.exp (-(k : ℝ) / 640))
                  ≤ ∑ j ∈ Finset.range (k ^ 3), (5 * (k : ℝ) ^ 2) *
                    (54 * Real.exp (-(k : ℝ) / 2) +
                      2 * 10 ^ 5 * blockVar (Sum.inr (k, j)) * Real.exp (-(k : ℝ) / 640)) :=
                    Finset.sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hanch j hj) (by
                      have hv0 : 0 ≤ blockVar (Sum.inr (k, j)) :=
                        Finset.sum_nonneg fun _ _ => by positivity
                      positivity)
                _ = (5 * (k : ℝ) ^ 2) * (((k ^ 3 : ℕ) : ℝ) * (54 * Real.exp (-(k : ℝ) / 2)) +
                      2 * 10 ^ 5 * (∑ j ∈ Finset.range (k ^ 3), blockVar (Sum.inr (k, j))) *
                        Real.exp (-(k : ℝ) / 640)) := by
                    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
                      nsmul_eq_mul, ← Finset.sum_mul, ← Finset.mul_sum]
                _ ≤ (5 * (k : ℝ) ^ 2) * (((k : ℝ) ^ 3) * (54 * Real.exp (-(k : ℝ) / 2)) +
                      2 * 10 ^ 5 * 4 * Real.exp (-(k : ℝ) / 640)) := by
                    rw [Nat.cast_pow]
                    have hmul := mul_le_mul_of_nonneg_left hsum_v (by positivity : (0 : ℝ) ≤ 2 * 10 ^ 5)
                    have hmul2 := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-(k : ℝ) / 640)).le
                    nlinarith
                _ = 270 * (k : ℝ) ^ 5 * Real.exp (-(1 / 2 : ℝ) * (k : ℝ)) +
                    4 * 10 ^ 6 * (k : ℝ) ^ 2 * Real.exp (-(1 / 640 : ℝ) * (k : ℝ)) := by
                    have he1 : -(k : ℝ) / 2 = -(1 / 2 : ℝ) * (k : ℝ) := by ring
                    have he2 : -(k : ℝ) / 640 = -(1 / 640 : ℝ) * (k : ℝ) := by ring
                    rw [he1, he2]; ring
            have hp5 := pow_mul_exp_neg_le 5 (c := 1 / 2) (by norm_num) hk1
            have hp2 := pow_mul_exp_neg_le 2 (c := 1 / 640) (by norm_num) hk1
            have hc5 : (((5 + 2).factorial : ℝ) / (1 / 2 : ℝ) ^ (5 + 2)) ≤ 10 ^ 6 := by
              have : (5 + 2).factorial = 5040 := by decide
              rw [this]; norm_num
            have hc2 : (((2 + 2).factorial : ℝ) / (1 / 640 : ℝ) ^ (2 + 2)) ≤ 10 ^ 13 := by
              have : (2 + 2).factorial = 24 := by decide
              rw [this]; norm_num
            have hk2nn : (0 : ℝ) ≤ 1 / (k : ℝ) ^ 2 := by positivity
            have h1' : 270 * (k : ℝ) ^ 5 * Real.exp (-(1 / 2 : ℝ) * (k : ℝ)) ≤
                270 * (10 ^ 6 : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
              have := mul_le_mul_of_nonneg_left (le_trans hp5 (mul_le_mul_of_nonneg_right hc5 hk2nn)) (by norm_num : (0 : ℝ) ≤ 270)
              linarith
            have h2' : 4 * 10 ^ 6 * (k : ℝ) ^ 2 * Real.exp (-(1 / 640 : ℝ) * (k : ℝ)) ≤
                4 * 10 ^ 6 * (10 ^ 13 : ℝ) * ((1 : ℝ) / (k : ℝ) ^ 2) := by
              have := mul_le_mul_of_nonneg_left (le_trans hp2 (mul_le_mul_of_nonneg_right hc2 hk2nn)) (by positivity : (0 : ℝ) ≤ 4 * 10 ^ 6)
              linarith
            linarith
        _ = (5 * (10 ^ 20 : ℝ)) * ∑ k ∈ Kset, (1 : ℝ) / (k : ℝ) ^ 2 := by rw [← Finset.mul_sum]
        _ ≤ (5 * (10 ^ 20 : ℝ)) * 2 :=
            mul_le_mul_of_nonneg_left (sum_inv_sq_le_two (blockK N + 1)) (by positivity)
        _ = (10 ^ 21 : ℝ) := by ring
    · have hemp : B = ∅ := by
        dsimp only [B, fullBlocks]; rw [if_neg hN3]; simp
      rw [hemp]; norm_num
  linarith

-- Uniform bound on the phase-freezing errors E_T and Ẽ_T (shared deterministic φ/ψ bound)
private lemma phase_freeze_coeff_le {p : ℕ} (hp3 : 3 ≤ p) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    let a := anchor (blockK p) (blockJ p)
    (-Real.log (p : ℝ) * Real.sin (t * Real.log (p : ℝ)) + a * Real.sin (t * a)) ^ 2 +
      (Real.log (p : ℝ) * Real.cos (t * Real.log (p : ℝ)) - a * Real.cos (t * a)) ^ 2 ≤
      18 / ((blockK p : ℝ) ^ 4) := by
  intro a
  have hk1 : 1 ≤ blockK p := blockK_ge_one hp3
  have hk_r : (1 : ℝ) ≤ (blockK p : ℝ) := by exact_mod_cast hk1
  have hab := anchor_bounds hp3
  have hdiff : |Real.log (p : ℝ) - a| ≤ 1 / (blockK p : ℝ) ^ 3 :=
    abs_le.mpr ⟨by linarith [hab.1], by linarith [hab.2.1]⟩
  have h1 : |-Real.log (p : ℝ) * Real.sin (t * Real.log (p : ℝ)) + a * Real.sin (t * a)| ≤
      3 / (blockK p : ℝ) ^ 2 := by
    have heq : -Real.log (p : ℝ) * Real.sin (t * Real.log (p : ℝ)) + a * Real.sin (t * a) =
        -(Real.log (p : ℝ) - a) * Real.sin (t * Real.log (p : ℝ)) -
          a * (Real.sin (t * Real.log (p : ℝ)) - Real.sin (t * a)) := by ring
    rw [heq]
    have ht1 : |-(Real.log (p : ℝ) - a) * Real.sin (t * Real.log (p : ℝ))| ≤
        1 / (blockK p : ℝ) ^ 3 := by
      rw [abs_mul, abs_neg]
      calc |Real.log (p : ℝ) - a| * |Real.sin (t * Real.log (p : ℝ))|
          ≤ (1 / (blockK p : ℝ) ^ 3) * 1 := mul_le_mul hdiff (Real.abs_sin_le_one _) (abs_nonneg _) (by positivity)
        _ = 1 / (blockK p : ℝ) ^ 3 := mul_one _
    have ht2 : |a * (Real.sin (t * Real.log (p : ℝ)) - Real.sin (t * a))| ≤
        ((blockK p : ℝ) + 1) / (blockK p : ℝ) ^ 3 := by
      rw [abs_mul, abs_of_nonneg hab.2.2.1]
      have hsin : |Real.sin (t * Real.log (p : ℝ)) - Real.sin (t * a)| ≤ 1 / (blockK p : ℝ) ^ 3 := by
        calc |Real.sin (t * Real.log (p : ℝ)) - Real.sin (t * a)|
            ≤ |t * Real.log (p : ℝ) - t * a| := Real.abs_sin_sub_sin_le _ _
          _ = t * |Real.log (p : ℝ) - a| := by rw [← mul_sub, abs_mul, abs_of_nonneg ht.1]
          _ ≤ 1 * (1 / (blockK p : ℝ) ^ 3) := mul_le_mul ht.2 hdiff (abs_nonneg _) zero_le_one
          _ = 1 / (blockK p : ℝ) ^ 3 := one_mul _
      calc a * |Real.sin (t * Real.log (p : ℝ)) - Real.sin (t * a)|
          ≤ ((blockK p : ℝ) + 1) * (1 / (blockK p : ℝ) ^ 3) :=
            mul_le_mul hab.2.2.2 hsin (abs_nonneg _) (by positivity)
        _ = ((blockK p : ℝ) + 1) / (blockK p : ℝ) ^ 3 := by ring
    have htri := abs_sub (-(Real.log (p : ℝ) - a) * Real.sin (t * Real.log (p : ℝ)))
      (a * (Real.sin (t * Real.log (p : ℝ)) - Real.sin (t * a)))
    have hcomb : 1 / (blockK p : ℝ) ^ 3 + ((blockK p : ℝ) + 1) / (blockK p : ℝ) ^ 3 ≤
        3 / (blockK p : ℝ) ^ 2 := by
      rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have h2 : |Real.log (p : ℝ) * Real.cos (t * Real.log (p : ℝ)) - a * Real.cos (t * a)| ≤
      3 / (blockK p : ℝ) ^ 2 := by
    have heq : Real.log (p : ℝ) * Real.cos (t * Real.log (p : ℝ)) - a * Real.cos (t * a) =
        (Real.log (p : ℝ) - a) * Real.cos (t * Real.log (p : ℝ)) +
          a * (Real.cos (t * Real.log (p : ℝ)) - Real.cos (t * a)) := by ring
    rw [heq]
    have ht1 : |(Real.log (p : ℝ) - a) * Real.cos (t * Real.log (p : ℝ))| ≤
        1 / (blockK p : ℝ) ^ 3 := by
      rw [abs_mul]
      calc |Real.log (p : ℝ) - a| * |Real.cos (t * Real.log (p : ℝ))|
          ≤ (1 / (blockK p : ℝ) ^ 3) * 1 := mul_le_mul hdiff (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
        _ = 1 / (blockK p : ℝ) ^ 3 := mul_one _
    have ht2 : |a * (Real.cos (t * Real.log (p : ℝ)) - Real.cos (t * a))| ≤
        ((blockK p : ℝ) + 1) / (blockK p : ℝ) ^ 3 := by
      rw [abs_mul, abs_of_nonneg hab.2.2.1]
      have hcos : |Real.cos (t * Real.log (p : ℝ)) - Real.cos (t * a)| ≤ 1 / (blockK p : ℝ) ^ 3 := by
        calc |Real.cos (t * Real.log (p : ℝ)) - Real.cos (t * a)|
            ≤ |t * Real.log (p : ℝ) - t * a| := Real.abs_cos_sub_cos_le _ _
          _ = t * |Real.log (p : ℝ) - a| := by rw [← mul_sub, abs_mul, abs_of_nonneg ht.1]
          _ ≤ 1 * (1 / (blockK p : ℝ) ^ 3) := mul_le_mul ht.2 hdiff (abs_nonneg _) zero_le_one
          _ = 1 / (blockK p : ℝ) ^ 3 := one_mul _
      calc a * |Real.cos (t * Real.log (p : ℝ)) - Real.cos (t * a)|
          ≤ ((blockK p : ℝ) + 1) * (1 / (blockK p : ℝ) ^ 3) :=
            mul_le_mul hab.2.2.2 hcos (abs_nonneg _) (by positivity)
        _ = ((blockK p : ℝ) + 1) / (blockK p : ℝ) ^ 3 := by ring
    have htri := abs_add_le ((Real.log (p : ℝ) - a) * Real.cos (t * Real.log (p : ℝ)))
      (a * (Real.cos (t * Real.log (p : ℝ)) - Real.cos (t * a)))
    have hcomb : 1 / (blockK p : ℝ) ^ 3 + ((blockK p : ℝ) + 1) / (blockK p : ℝ) ^ 3 ≤
        3 / (blockK p : ℝ) ^ 2 := by
      rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith
  have hs1 : (-Real.log (p : ℝ) * Real.sin (t * Real.log (p : ℝ)) + a * Real.sin (t * a)) ^ 2 ≤
      9 / (blockK p : ℝ) ^ 4 := by
    rw [← sq_abs]
    calc _ ≤ (3 / (blockK p : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = 9 / (blockK p : ℝ) ^ 4 := by ring
  have hs2 : (Real.log (p : ℝ) * Real.cos (t * Real.log (p : ℝ)) - a * Real.cos (t * a)) ^ 2 ≤
      9 / (blockK p : ℝ) ^ 4 := by
    rw [← sq_abs]
    calc _ ≤ (3 / (blockK p : ℝ) ^ 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h2 2
      _ = 9 / (blockK p : ℝ) ^ 4 := by ring
  have h18 : 9 / (blockK p : ℝ) ^ 4 + 9 / (blockK p : ℝ) ^ 4 = 18 / (blockK p : ℝ) ^ 4 := by ring
  linarith

private lemma sum_fullPrimes_inv_k4_le (N : ℕ) :
    ∑ p ∈ ((Finset.range (N + 1)).filter Nat.Prime).filter
        (fun p => 3 ≤ p ∧ keyLt (blockKey p) (blockKey N)),
      (18 / ((blockK p : ℝ) ^ 4)) * ((1 : ℝ) / (p : ℝ)) ≤ 144 := by
  let Pfull := ((Finset.range (N + 1)).filter Nat.Prime).filter
    (fun p => 3 ≤ p ∧ keyLt (blockKey p) (blockKey N))
  by_cases hN3 : 3 ≤ N
  · let Kset := Finset.Ico 1 (blockK N + 1)
    let D : ℕ → Finset ℕ := fun k =>
      (Finset.range (3 ^ (k + 1))).filter (fun p => p.Prime ∧ 3 ≤ p ∧ blockK p = k)
    have hdisj : (Kset : Set ℕ).PairwiseDisjoint D := by
      intro k1 _ k2 _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [D, Finset.mem_filter] at hp1 hp2
      exact hne (hp1.2.2.2.symm.trans hp2.2.2.2)
    have hsub : Pfull ⊆ Kset.biUnion D := fun p hp => by
      simp only [Pfull, Finset.mem_filter, Finset.mem_range] at hp
      simp only [Finset.mem_biUnion, Kset, Finset.mem_Ico, D, Finset.mem_filter, Finset.mem_range]
      exact ⟨blockK p, ⟨blockK_ge_one hp.2.1, Nat.lt_succ_of_le (blockKey_mono_le hp.2.1 (by omega)).1⟩,
        lt_three_pow_blockK_succ hp.2.1, hp.1.2, hp.2.1, rfl⟩
    calc ∑ p ∈ Pfull, (18 / ((blockK p : ℝ) ^ 4)) * ((1 : ℝ) / (p : ℝ))
        ≤ ∑ p ∈ Kset.biUnion D, (18 / ((blockK p : ℝ) ^ 4)) * ((1 : ℝ) / (p : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = ∑ k ∈ Kset, ∑ p ∈ D k, (18 / ((blockK p : ℝ) ^ 4)) * ((1 : ℝ) / (p : ℝ)) :=
          Finset.sum_biUnion hdisj
      _ ≤ ∑ k ∈ Kset, 72 * ((1 : ℝ) / (k : ℝ) ^ 2) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          have hrew : ∑ p ∈ D k, (18 / ((blockK p : ℝ) ^ 4)) * ((1 : ℝ) / (p : ℝ)) =
              (18 / (k : ℝ) ^ 4) * ∑ p ∈ D k, (1 : ℝ) / (p : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun p hp => ?_
            have hkp : blockK p = k := (Finset.mem_filter.mp hp).2.2.2
            rw [hkp]
          rw [hrew]
          have hd := dyadic_prime_var_le hk1
          have hk_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have hpow4 : (1 : ℝ) / (k : ℝ) ^ 4 ≤ 1 / (k : ℝ) ^ 2 := by
            refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
            have h1k2 : (1 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
            calc (k : ℝ) ^ 2 = (k : ℝ) ^ 2 * 1 := by ring
              _ ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h1k2 (sq_nonneg _)
              _ = (k : ℝ) ^ 4 := by ring
          calc (18 / (k : ℝ) ^ 4) * ∑ p ∈ D k, (1 : ℝ) / (p : ℝ)
              ≤ (18 / (k : ℝ) ^ 4) * 4 := mul_le_mul_of_nonneg_left hd (by positivity)
            _ = 72 * ((1 : ℝ) / (k : ℝ) ^ 4) := by ring
            _ ≤ 72 * ((1 : ℝ) / (k : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hpow4 (by norm_num)
      _ = 72 * ∑ k ∈ Kset, (1 : ℝ) / (k : ℝ) ^ 2 := by rw [← Finset.mul_sum]
      _ ≤ 72 * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_le_two (blockK N + 1)) (by norm_num)
      _ = 144 := by norm_num
  · have hemp : Pfull = ∅ := by
      ext p; simp only [Pfull, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      omega
    dsimp only [Pfull] at hemp; rw [hemp]; norm_num

-- Uniform bound on single partial block variance * (1 + (k + 1)^2) ≤ 30
private lemma partial_block_var_weighted_le (N : ℕ) :
    let Ppart := ((Finset.range (N + 1)).filter Nat.Prime).filter
      (fun p => 3 ≤ p ∧ ¬keyLt (blockKey p) (blockKey N))
    ∑ p ∈ Ppart, (1 + (Real.log (p : ℝ)) ^ 2) * ((1 : ℝ) / (p : ℝ)) ≤ 30 := by
  intro Ppart
  by_cases hN3 : 3 ≤ N
  · let k := blockK N
    let j := blockJ N
    have hk1 : 1 ≤ k := blockK_ge_one hN3
    have hsub : Ppart ⊆ blockMembers (Sum.inr (k, j)) := fun p hp => by
      simp only [Ppart, Finset.mem_filter, Finset.mem_range] at hp
      have hkey : blockKey p = (k, j) := by
        by_contra hne
        exact hp.2.2 (keyLt_of_le_ne hp.2.1 (by omega) hne)
      exact (mem_blockMembers_iff (Sum.inr (k, j)) p).mpr (by unfold owner; rw [if_pos ⟨hp.1.2, hp.2.1⟩, hkey])
    have hlog_le : ∀ p ∈ Ppart, 1 + (Real.log (p : ℝ)) ^ 2 ≤ 5 * (k : ℝ) ^ 2 := fun p hp => by
      have hp3 : 3 ≤ p := (Finset.mem_filter.mp hp).2.1
      have hkey : blockKey p = (k, j) := (block_elem_prime_ge_three ⟨p, hsub hp⟩).2.2
      have hkp : blockK p = k := congrArg Prod.fst hkey
      have hlt : Real.log (p : ℝ) < (k : ℝ) + 1 := by
        rw [← hkp]; exact Nat.lt_floor_add_one _
      have hnn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
      have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
      nlinarith
    have hsum_bv : ∑ p ∈ Ppart, (1 : ℝ) / (p : ℝ) ≤ blockVar (Sum.inr (k, j)) := by
      have hrew : blockVar (Sum.inr (k, j)) =
          ∑ p ∈ blockMembers (Sum.inr (k, j)), (1 : ℝ) / (p : ℝ) := by
        unfold blockVar
        exact Finset.sum_coe_sort (blockMembers (Sum.inr (k, j))) (fun p => (1 : ℝ) / (p : ℝ))
      rw [hrew]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have hbv := blockVar_single_le (j := j) hk1
    have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hterm1 : 5 * (k : ℝ) ^ 2 * (4 / (k : ℝ) ^ 3) ≤ 20 := by
      have hk_ne : (k : ℝ) ≠ 0 := by positivity
      have h1 : 5 * (k : ℝ) ^ 2 * (4 / (k : ℝ) ^ 3) = 20 / (k : ℝ) := by field_simp; ring
      rw [h1, div_le_iff₀ (by positivity)]; linarith
    have hterm2 : 5 * (k : ℝ) ^ 2 * Real.exp (-(k : ℝ)) ≤ 10 := by
      have h2 := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ (k : ℝ) by positivity) 3
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h2
      have hsq : (k : ℝ) ^ 2 / 2 ≤ Real.exp (k : ℝ) := by norm_num at h2; linarith
      have hmul := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-(k : ℝ))).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
      linarith
    calc ∑ p ∈ Ppart, (1 + (Real.log (p : ℝ)) ^ 2) * ((1 : ℝ) / (p : ℝ))
        ≤ ∑ p ∈ Ppart, (5 * (k : ℝ) ^ 2) * ((1 : ℝ) / (p : ℝ)) :=
          Finset.sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (hlog_le p hp) (by positivity)
      _ = (5 * (k : ℝ) ^ 2) * ∑ p ∈ Ppart, (1 : ℝ) / (p : ℝ) := by rw [← Finset.mul_sum]
      _ ≤ (5 * (k : ℝ) ^ 2) * (4 / (k : ℝ) ^ 3 + Real.exp (-(k : ℝ))) :=
          mul_le_mul_of_nonneg_left (le_trans hsum_bv hbv) (by positivity)
      _ = 5 * (k : ℝ) ^ 2 * (4 / (k : ℝ) ^ 3) + 5 * (k : ℝ) ^ 2 * Real.exp (-(k : ℝ)) := by ring
      _ ≤ 30 := by linarith
  · have hemp : Ppart = ∅ := by
      ext p; simp only [Ppart, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      omega
    rw [hemp]; norm_num

-- Uniform bound on the p = 2 single-prime term D_2
private lemma prime_two_term_l2_bound (N : ℕ) :
    let P2 := ((Finset.range (N + 1)).filter Nat.Prime).filter (fun p => p < 3)
    let f : ℝ → GlobalSpace → ℝ := fun h ω =>
      ∑ p ∈ P2, ((Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) -
          gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ))) * Real.cos (h * Real.log (p : ℝ)) +
        (Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) -
          gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ))) * Real.sin (h * Real.log (p : ℝ)))
    let f' : ℝ → GlobalSpace → ℝ := fun h ω =>
      ∑ p ∈ P2, ((Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) -
          gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ))) * (-Real.log (p : ℝ) * Real.sin (h * Real.log (p : ℝ))) +
        (Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) -
          gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ))) * (Real.log (p : ℝ) * Real.cos (h * Real.log (p : ℝ))))
    Integrable (fun ω => (f 0 ω) ^ 2 + ∫ t in (0 : ℝ)..1, (f' t ω) ^ 2) globalMeasure ∧
    ∫ ω, ((f 0 ω) ^ 2 + ∫ t in (0 : ℝ)..1, (f' t ω) ^ 2) ∂globalMeasure ≤ 20 := by
  intro P2 f f'
  by_cases h2 : 2 ≤ N
  · have hP2 : P2 = {2} := by
      ext p; simp only [P2, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨_, hpr⟩, hlt⟩; have := hpr.two_le; omega
      · rintro rfl; exact ⟨⟨by omega, Nat.prime_two⟩, by omega⟩
    let U2 : GlobalSpace → ℝ := fun ω =>
      Real.cos (thetaGlobal 2 ω) / Real.sqrt 2 - gGlobal (false, 2) ω / Real.sqrt (2 * (2 : ℝ))
    let V2 : GlobalSpace → ℝ := fun ω =>
      Real.sin (thetaGlobal 2 ω) / Real.sqrt 2 - gGlobal (true, 2) ω / Real.sqrt (2 * (2 : ℝ))
    have ht2 := theta_term_moments 2 (by omega)
    have hg2 := gauss_term_moments 2 (by omega)
    have hUm : Measurable U2 :=
      ((Real.continuous_cos.measurable.comp (measurable_thetaGlobal 2)).div_const _).sub
        ((measurable_gGlobal (false, 2)).div_const _)
    have hVm : Measurable V2 :=
      ((Real.continuous_sin.measurable.comp (measurable_thetaGlobal 2)).div_const _).sub
        ((measurable_gGlobal (true, 2)).div_const _)
    have hU2_int : Integrable (fun ω => (U2 ω) ^ 2) globalMeasure :=
      Integrable.mono' ((ht2.1.add hg2.1).const_mul 2) (hUm.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          dsimp only [Pi.add_apply, U2]; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
          rw [this]
          nlinarith [sq_nonneg (Real.cos (thetaGlobal 2 ω) / Real.sqrt ((2 : ℕ) : ℝ) +
            gGlobal (false, 2) ω / Real.sqrt (2 * ((2 : ℕ) : ℝ)))])
    have hV2_int : Integrable (fun ω => (V2 ω) ^ 2) globalMeasure :=
      Integrable.mono' ((ht2.2.1.add hg2.2.1).const_mul 2) (hVm.pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun ω => by
          dsimp only [Pi.add_apply, V2]; rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have : (2 : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
          rw [this]
          nlinarith [sq_nonneg (Real.sin (thetaGlobal 2 ω) / Real.sqrt ((2 : ℕ) : ℝ) +
            gGlobal (true, 2) ω / Real.sqrt (2 * ((2 : ℕ) : ℝ)))])
    have hpt_f0 : ∀ ω, (f 0 ω) ^ 2 = (U2 ω) ^ 2 := fun ω => by
      dsimp only [f, U2]; rw [hP2, Finset.sum_singleton]; simp
    have hpt_int : ∀ ω, ∫ t in (0 : ℝ)..1, (f' t ω) ^ 2 =
        (U2 ω) ^ 2 * (∫ t in (0 : ℝ)..1, (-Real.log 2 * Real.sin (t * Real.log 2)) ^ 2) +
        (2 * U2 ω * V2 ω) * (∫ t in (0 : ℝ)..1, (-Real.log 2 * Real.sin (t * Real.log 2)) * (Real.log 2 * Real.cos (t * Real.log 2))) +
        (V2 ω) ^ 2 * (∫ t in (0 : ℝ)..1, (Real.log 2 * Real.cos (t * Real.log 2)) ^ 2) := fun ω => by
      have hsq : ∀ t, (f' t ω) ^ 2 =
          (U2 ω) ^ 2 * (-Real.log 2 * Real.sin (t * Real.log 2)) ^ 2 +
          (2 * U2 ω * V2 ω) * ((-Real.log 2 * Real.sin (t * Real.log 2)) * (Real.log 2 * Real.cos (t * Real.log 2))) +
          (V2 ω) ^ 2 * (Real.log 2 * Real.cos (t * Real.log 2)) ^ 2 := fun t => by
        dsimp only [f', U2, V2]; rw [hP2, Finset.sum_singleton]; norm_num; ring
      simp_rw [hsq]
      have i1 : IntervalIntegrable (fun t => (U2 ω) ^ 2 * (-Real.log 2 * Real.sin (t * Real.log 2)) ^ 2) volume 0 1 :=
        (by fun_prop : Continuous _).intervalIntegrable 0 1
      have i2 : IntervalIntegrable (fun t => (2 * U2 ω * V2 ω) * ((-Real.log 2 * Real.sin (t * Real.log 2)) * (Real.log 2 * Real.cos (t * Real.log 2)))) volume 0 1 :=
        (by fun_prop : Continuous _).intervalIntegrable 0 1
      have i3 : IntervalIntegrable (fun t => (V2 ω) ^ 2 * (Real.log 2 * Real.cos (t * Real.log 2)) ^ 2) volume 0 1 :=
        (by fun_prop : Continuous _).intervalIntegrable 0 1
      have i12 : IntervalIntegrable (fun t => (U2 ω) ^ 2 * (-Real.log 2 * Real.sin (t * Real.log 2)) ^ 2 +
          (2 * U2 ω * V2 ω) * ((-Real.log 2 * Real.sin (t * Real.log 2)) * (Real.log 2 * Real.cos (t * Real.log 2)))) volume 0 1 := i1.add i2
      rw [intervalIntegral.integral_add i12 i3, intervalIntegral.integral_add i1 i2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul]
    have hUV_int : Integrable (fun ω => 2 * U2 ω * V2 ω) globalMeasure :=
      Integrable.mono' ((hU2_int.add hV2_int).const_mul 2)
        ((measurable_const.mul hUm).mul hVm).aestronglyMeasurable (ae_of_all _ fun ω => by
          dsimp only [Pi.add_apply]
          rw [Real.norm_eq_abs, mul_assoc, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul]
          nlinarith [sq_nonneg (|U2 ω| - |V2 ω|), sq_abs (U2 ω), sq_abs (V2 ω),
            sq_nonneg (U2 ω), sq_nonneg (V2 ω)])
    have hfp_int : Integrable (fun ω => ∫ t in (0 : ℝ)..1, (f' t ω) ^ 2) globalMeasure := by
      simp_rw [hpt_int]
      exact ((hU2_int.mul_const _).add (hUV_int.mul_const _)).add (hV2_int.mul_const _)
    have hpt_le : ∀ ω, (f 0 ω) ^ 2 + ∫ t in (0 : ℝ)..1, (f' t ω) ^ 2 ≤
        2 * ((U2 ω) ^ 2 + (V2 ω) ^ 2) := fun ω => by
      have hlog2 : Real.log 2 ≤ 1 := by
        have hlt : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have := Real.log_le_log (by norm_num) hlt
        rwa [Real.log_exp] at this
      have hlog0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      have hint_le : ∫ t in (0 : ℝ)..1, (f' t ω) ^ 2 ≤ (U2 ω) ^ 2 + (V2 ω) ^ 2 := by
        calc ∫ t in (0 : ℝ)..1, (f' t ω) ^ 2
            ≤ ∫ _t in (0 : ℝ)..1, ((U2 ω) ^ 2 + (V2 ω) ^ 2) := by
              refine intervalIntegral.integral_mono_on zero_le_one
                ((by dsimp only [f']; fun_prop : Continuous _).intervalIntegrable 0 1)
                intervalIntegrable_const fun t _ => ?_
              have hval : f' t ω = U2 ω * (-Real.log 2 * Real.sin (t * Real.log 2)) +
                  V2 ω * (Real.log 2 * Real.cos (t * Real.log 2)) := by
                dsimp only [f', U2, V2]; rw [hP2, Finset.sum_singleton]; norm_num
              rw [hval]
              have hcs : (U2 ω * (-Real.log 2 * Real.sin (t * Real.log 2)) +
                  V2 ω * (Real.log 2 * Real.cos (t * Real.log 2))) ^ 2 ≤
                  ((U2 ω) ^ 2 + (V2 ω) ^ 2) * (Real.log 2) ^ 2 := by
                have htr : (-Real.log 2 * Real.sin (t * Real.log 2)) ^ 2 +
                    (Real.log 2 * Real.cos (t * Real.log 2)) ^ 2 = (Real.log 2) ^ 2 := by
                  nlinarith [Real.cos_sq_add_sin_sq (t * Real.log 2)]
                nlinarith [sq_nonneg (U2 ω * (Real.log 2 * Real.cos (t * Real.log 2)) -
                  V2 ω * (-Real.log 2 * Real.sin (t * Real.log 2)))]
              have hlog2_sq : (Real.log 2) ^ 2 ≤ 1 := by nlinarith
              nlinarith [sq_nonneg (U2 ω), sq_nonneg (V2 ω)]
          _ = (U2 ω) ^ 2 + (V2 ω) ^ 2 := by simp
      rw [hpt_f0 ω]; nlinarith [sq_nonneg (V2 ω)]
    have hf0_i : Integrable (fun ω => (f 0 ω) ^ 2) globalMeasure := by
      simp_rw [hpt_f0]; exact hU2_int
    refine ⟨hf0_i.add hfp_int, ?_⟩
    have hsum_int : ∫ ω, ((U2 ω) ^ 2 + (V2 ω) ^ 2) ∂globalMeasure ≤ 2 := by
      have hbd : ∀ ω, (U2 ω) ^ 2 + (V2 ω) ^ 2 ≤
          2 * (((Real.cos (thetaGlobal 2 ω) / Real.sqrt ((2 : ℕ) : ℝ)) ^ 2 +
                (Real.sin (thetaGlobal 2 ω) / Real.sqrt ((2 : ℕ) : ℝ)) ^ 2) +
               ((gGlobal (false, 2) ω / Real.sqrt (2 * ((2 : ℕ) : ℝ))) ^ 2 +
                (gGlobal (true, 2) ω / Real.sqrt (2 * ((2 : ℕ) : ℝ))) ^ 2)) := fun ω => by
        dsimp only [U2, V2]
        have h2c : ((2 : ℕ) : ℝ) = 2 := by norm_num
        simp only [h2c]
        nlinarith [sq_nonneg (Real.cos (thetaGlobal 2 ω) / Real.sqrt 2 + gGlobal (false, 2) ω / Real.sqrt (2 * 2)),
          sq_nonneg (Real.sin (thetaGlobal 2 ω) / Real.sqrt 2 + gGlobal (true, 2) ω / Real.sqrt (2 * 2))]
      have hth_sq : Integrable (fun ω =>
          (Real.cos (thetaGlobal 2 ω) / Real.sqrt ((2 : ℕ) : ℝ)) ^ 2 +
          (Real.sin (thetaGlobal 2 ω) / Real.sqrt ((2 : ℕ) : ℝ)) ^ 2) globalMeasure :=
        ht2.1.add ht2.2.1
      have hg_sq : Integrable (fun ω =>
          (gGlobal (false, 2) ω / Real.sqrt (2 * ((2 : ℕ) : ℝ))) ^ 2 +
          (gGlobal (true, 2) ω / Real.sqrt (2 * ((2 : ℕ) : ℝ))) ^ 2) globalMeasure :=
        hg2.1.add hg2.2.1
      calc ∫ ω, ((U2 ω) ^ 2 + (V2 ω) ^ 2) ∂globalMeasure
          ≤ ∫ ω, 2 * (((Real.cos (thetaGlobal 2 ω) / Real.sqrt ((2 : ℕ) : ℝ)) ^ 2 +
                (Real.sin (thetaGlobal 2 ω) / Real.sqrt ((2 : ℕ) : ℝ)) ^ 2) +
               ((gGlobal (false, 2) ω / Real.sqrt (2 * ((2 : ℕ) : ℝ))) ^ 2 +
                (gGlobal (true, 2) ω / Real.sqrt (2 * ((2 : ℕ) : ℝ))) ^ 2)) ∂globalMeasure :=
            integral_mono (hU2_int.add hV2_int) ((hth_sq.add hg_sq).const_mul 2) hbd
        _ = 2 * ((∫ ω, ((Real.cos (thetaGlobal 2 ω) / Real.sqrt ((2 : ℕ) : ℝ)) ^ 2 +
                (Real.sin (thetaGlobal 2 ω) / Real.sqrt ((2 : ℕ) : ℝ)) ^ 2) ∂globalMeasure) +
               (∫ ω, ((gGlobal (false, 2) ω / Real.sqrt (2 * ((2 : ℕ) : ℝ))) ^ 2 +
                (gGlobal (true, 2) ω / Real.sqrt (2 * ((2 : ℕ) : ℝ))) ^ 2) ∂globalMeasure)) := by
            rw [integral_const_mul, integral_add hth_sq hg_sq]
        _ = 2 := by rw [ht2.2.2.2.2, hg2.2.2.2.2]; norm_num
    calc ∫ ω, ((f 0 ω) ^ 2 + ∫ t in (0 : ℝ)..1, (f' t ω) ^ 2) ∂globalMeasure
        ≤ ∫ ω, 2 * ((U2 ω) ^ 2 + (V2 ω) ^ 2) ∂globalMeasure :=
          integral_mono (hf0_i.add hfp_int)
            ((hU2_int.add hV2_int).const_mul 2) hpt_le
      _ = 2 * ∫ ω, ((U2 ω) ^ 2 + (V2 ω) ^ 2) ∂globalMeasure := integral_const_mul _ _
      _ ≤ 20 := by linarith
  · have hP2 : P2 = ∅ := by
      ext p; simp only [P2, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
      rintro ⟨⟨hpN, hpr⟩, _⟩; have := hpr.two_le; omega
    have hzero : (fun ω => (f 0 ω) ^ 2 + ∫ t in (0 : ℝ)..1, (f' t ω) ^ 2) = fun _ => 0 := by
      ext ω; dsimp only [f, f']; rw [hP2]; simp
    rw [hzero]
    exact ⟨integrable_const 0, by simp⟩

-- Uniform L^2 bounds for terms 3, 4, 5, 6
private lemma phase_freeze_theta_l2 (N : ℕ) :
    let Pfull := ((Finset.range (N + 1)).filter Nat.Prime).filter
      (fun p => 3 ≤ p ∧ keyLt (blockKey p) (blockKey N))
    let f3 : ℝ → GlobalSpace → ℝ := fun h ω =>
      ∑ p ∈ Pfull, (Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) *
          (Real.cos (h * Real.log (p : ℝ)) - Real.cos (h * anchor (blockK p) (blockJ p))) +
        Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) *
          (Real.sin (h * Real.log (p : ℝ)) - Real.sin (h * anchor (blockK p) (blockJ p))))
    let f3' : ℝ → GlobalSpace → ℝ := fun h ω =>
      ∑ p ∈ Pfull, (Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) *
          (-Real.log (p : ℝ) * Real.sin (h * Real.log (p : ℝ)) +
            anchor (blockK p) (blockJ p) * Real.sin (h * anchor (blockK p) (blockJ p))) +
        Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) *
          (Real.log (p : ℝ) * Real.cos (h * Real.log (p : ℝ)) -
            anchor (blockK p) (blockJ p) * Real.cos (h * anchor (blockK p) (blockJ p))))
    Integrable (fun ω => (f3 0 ω) ^ 2 + ∫ t in (0 : ℝ)..1, (f3' t ω) ^ 2) globalMeasure ∧
    ∫ ω, ((f3 0 ω) ^ 2 + ∫ t in (0 : ℝ)..1, (f3' t ω) ^ 2) ∂globalMeasure ≤ 144 := by
  intro Pfull f3 f3'
  have hf30 : ∀ ω, f3 0 ω = 0 := fun ω => by dsimp only [f3]; simp
  have ho := ortho_pair_sum_l2 Pfull
    (fun p ω => Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ))
    (fun p ω => Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ))
    (fun p t => -Real.log (p : ℝ) * Real.sin (t * Real.log (p : ℝ)) +
      anchor (blockK p) (blockJ p) * Real.sin (t * anchor (blockK p) (blockJ p)))
    (fun p t => Real.log (p : ℝ) * Real.cos (t * Real.log (p : ℝ)) -
      anchor (blockK p) (blockJ p) * Real.cos (t * anchor (blockK p) (blockJ p)))
    (fun p => 18 / ((blockK p : ℝ) ^ 4))
    (fun p _ => (Real.continuous_cos.measurable.comp (measurable_thetaGlobal p)).div_const _)
    (fun p _ => (Real.continuous_sin.measurable.comp (measurable_thetaGlobal p)).div_const _)
    (fun p hp => (theta_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).1)
    (fun p hp => (theta_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).2.1)
    (fun p hp => (theta_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).2.2.1)
    (fun p hp => (theta_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).2.2.2.1)
    (fun p _ q _ hne => theta_pair_indep hne)
    (fun _ _ => by fun_prop) (fun _ _ => by fun_prop)
    (fun p hp t ht => phase_freeze_coeff_le (Finset.mem_filter.mp hp).2.1 ht)
  simp_rw [hf30, zero_pow (by norm_num : 2 ≠ 0), zero_add]
  refine ⟨ho.1, le_trans ho.2 ?_⟩
  have heq : ∑ p ∈ Pfull, (18 / ((blockK p : ℝ) ^ 4)) *
      ∫ ω, ((Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ)) ^ 2 +
        (Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ)) ^ 2) ∂globalMeasure =
      ∑ p ∈ Pfull, (18 / ((blockK p : ℝ) ^ 4)) * ((1 : ℝ) / (p : ℝ)) :=
    Finset.sum_congr rfl fun p hp => by
      rw [(theta_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).2.2.2.2]
  rw [heq]; exact sum_fullPrimes_inv_k4_le N

private lemma phase_freeze_gauss_l2 (N : ℕ) :
    let Pfull := ((Finset.range (N + 1)).filter Nat.Prime).filter
      (fun p => 3 ≤ p ∧ keyLt (blockKey p) (blockKey N))
    let f4 : ℝ → GlobalSpace → ℝ := fun h ω =>
      ∑ p ∈ Pfull, (gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ)) *
          (Real.cos (h * Real.log (p : ℝ)) - Real.cos (h * anchor (blockK p) (blockJ p))) +
        gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ)) *
          (Real.sin (h * Real.log (p : ℝ)) - Real.sin (h * anchor (blockK p) (blockJ p))))
    let f4' : ℝ → GlobalSpace → ℝ := fun h ω =>
      ∑ p ∈ Pfull, (gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ)) *
          (-Real.log (p : ℝ) * Real.sin (h * Real.log (p : ℝ)) +
            anchor (blockK p) (blockJ p) * Real.sin (h * anchor (blockK p) (blockJ p))) +
        gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ)) *
          (Real.log (p : ℝ) * Real.cos (h * Real.log (p : ℝ)) -
            anchor (blockK p) (blockJ p) * Real.cos (h * anchor (blockK p) (blockJ p))))
    Integrable (fun ω => (f4 0 ω) ^ 2 + ∫ t in (0 : ℝ)..1, (f4' t ω) ^ 2) globalMeasure ∧
    ∫ ω, ((f4 0 ω) ^ 2 + ∫ t in (0 : ℝ)..1, (f4' t ω) ^ 2) ∂globalMeasure ≤ 144 := by
  intro Pfull f4 f4'
  have hf40 : ∀ ω, f4 0 ω = 0 := fun ω => by dsimp only [f4]; simp
  have ho := ortho_pair_sum_l2 Pfull
    (fun p ω => gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ)))
    (fun p ω => gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ)))
    (fun p t => -Real.log (p : ℝ) * Real.sin (t * Real.log (p : ℝ)) +
      anchor (blockK p) (blockJ p) * Real.sin (t * anchor (blockK p) (blockJ p)))
    (fun p t => Real.log (p : ℝ) * Real.cos (t * Real.log (p : ℝ)) -
      anchor (blockK p) (blockJ p) * Real.cos (t * anchor (blockK p) (blockJ p)))
    (fun p => 18 / ((blockK p : ℝ) ^ 4))
    (fun p _ => (measurable_gGlobal (false, p)).div_const _)
    (fun p _ => (measurable_gGlobal (true, p)).div_const _)
    (fun p hp => (gauss_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).1)
    (fun p hp => (gauss_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).2.1)
    (fun p hp => (gauss_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).2.2.1)
    (fun p hp => (gauss_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).2.2.2.1)
    (fun p _ q _ hne => gauss_pair_indep hne)
    (fun _ _ => by fun_prop) (fun _ _ => by fun_prop)
    (fun p hp t ht => phase_freeze_coeff_le (Finset.mem_filter.mp hp).2.1 ht)
  simp_rw [hf40, zero_pow (by norm_num : 2 ≠ 0), zero_add]
  refine ⟨ho.1, le_trans ho.2 ?_⟩
  have heq : ∑ p ∈ Pfull, (18 / ((blockK p : ℝ) ^ 4)) *
      ∫ ω, ((gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ))) ^ 2 +
        (gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ))) ^ 2) ∂globalMeasure =
      ∑ p ∈ Pfull, (18 / ((blockK p : ℝ) ^ 4)) * ((1 : ℝ) / (p : ℝ)) :=
    Finset.sum_congr rfl fun p hp => by
      rw [(gauss_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).2.2.2.2]
  rw [heq]; exact sum_fullPrimes_inv_k4_le N

private lemma partial_theta_l2 (N : ℕ) :
    let Ppart := ((Finset.range (N + 1)).filter Nat.Prime).filter
      (fun p => 3 ≤ p ∧ ¬keyLt (blockKey p) (blockKey N))
    let f5 : ℝ → GlobalSpace → ℝ := fun h ω =>
      ∑ p ∈ Ppart, (Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) * Real.cos (h * Real.log (p : ℝ)) +
        Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) * Real.sin (h * Real.log (p : ℝ)))
    let f5' : ℝ → GlobalSpace → ℝ := fun h ω =>
      ∑ p ∈ Ppart, (Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) * (-Real.log (p : ℝ) * Real.sin (h * Real.log (p : ℝ))) +
        Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) * (Real.log (p : ℝ) * Real.cos (h * Real.log (p : ℝ))))
    Integrable (fun ω => (f5 0 ω) ^ 2 + ∫ t in (0 : ℝ)..1, (f5' t ω) ^ 2) globalMeasure ∧
    ∫ ω, ((f5 0 ω) ^ 2 + ∫ t in (0 : ℝ)..1, (f5' t ω) ^ 2) ∂globalMeasure ≤ 30 := by
  intro Ppart f5 f5'
  have h0 := ortho_pair_sum_l2_const Ppart
    (fun p ω => Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ))
    (fun p ω => Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ))
    (fun _ => 1) (fun _ => 0)
    (fun p _ => (Real.continuous_cos.measurable.comp (measurable_thetaGlobal p)).div_const _)
    (fun p _ => (Real.continuous_sin.measurable.comp (measurable_thetaGlobal p)).div_const _)
    (fun p hp => (theta_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).1)
    (fun p hp => (theta_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).2.1)
    (fun p hp => (theta_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).2.2.1)
    (fun p hp => (theta_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).2.2.2.1)
    (fun p _ q _ hne => theta_pair_indep hne)
  have hd := ortho_pair_sum_l2 Ppart
    (fun p ω => Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ))
    (fun p ω => Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ))
    (fun p t => -Real.log (p : ℝ) * Real.sin (t * Real.log (p : ℝ)))
    (fun p t => Real.log (p : ℝ) * Real.cos (t * Real.log (p : ℝ)))
    (fun p => (Real.log (p : ℝ)) ^ 2)
    (fun p _ => (Real.continuous_cos.measurable.comp (measurable_thetaGlobal p)).div_const _)
    (fun p _ => (Real.continuous_sin.measurable.comp (measurable_thetaGlobal p)).div_const _)
    (fun p hp => (theta_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).1)
    (fun p hp => (theta_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).2.1)
    (fun p hp => (theta_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).2.2.1)
    (fun p hp => (theta_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).2.2.2.1)
    (fun p _ q _ hne => theta_pair_indep hne)
    (fun _ _ => by fun_prop) (fun _ _ => by fun_prop)
    (fun p _ t _ => by nlinarith [Real.cos_sq_add_sin_sq (t * Real.log (p : ℝ))])
  have hf50 : (fun ω => (f5 0 ω) ^ 2) = fun ω =>
      (∑ p ∈ Ppart, (Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) * 1 +
        Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) * 0)) ^ 2 := by
    ext ω; dsimp only [f5]; simp
  have hf50_int : Integrable (fun ω => (f5 0 ω) ^ 2) globalMeasure := by rw [hf50]; exact h0.1
  refine ⟨hf50_int.add hd.1, ?_⟩
  rw [integral_add hf50_int hd.1, hf50]
  calc _ ≤ (∑ p ∈ Ppart, ((1 : ℝ) ^ 2 + (0 : ℝ) ^ 2) * ((1 : ℝ) / (p : ℝ))) +
        (∑ p ∈ Ppart, (Real.log (p : ℝ)) ^ 2 * ((1 : ℝ) / (p : ℝ))) := by
        have h1 := h0.2
        have h2 := hd.2
        have hr1 : ∑ p ∈ Ppart, ((1 : ℝ) ^ 2 + (0 : ℝ) ^ 2) *
            ∫ ω, ((Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ)) ^ 2 +
              (Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ)) ^ 2) ∂globalMeasure =
            ∑ p ∈ Ppart, ((1 : ℝ) ^ 2 + (0 : ℝ) ^ 2) * ((1 : ℝ) / (p : ℝ)) :=
          Finset.sum_congr rfl fun p hp => by
            rw [(theta_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).2.2.2.2]
        have hr2 : ∑ p ∈ Ppart, (Real.log (p : ℝ)) ^ 2 *
            ∫ ω, ((Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ)) ^ 2 +
              (Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ)) ^ 2) ∂globalMeasure =
            ∑ p ∈ Ppart, (Real.log (p : ℝ)) ^ 2 * ((1 : ℝ) / (p : ℝ)) :=
          Finset.sum_congr rfl fun p hp => by
            rw [(theta_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).2.2.2.2]
        linarith
    _ = ∑ p ∈ Ppart, (1 + (Real.log (p : ℝ)) ^ 2) * ((1 : ℝ) / (p : ℝ)) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ => by ring
    _ ≤ 30 := partial_block_var_weighted_le N

private lemma partial_gauss_l2 (N : ℕ) :
    let Ppart := ((Finset.range (N + 1)).filter Nat.Prime).filter
      (fun p => 3 ≤ p ∧ ¬keyLt (blockKey p) (blockKey N))
    let f6 : ℝ → GlobalSpace → ℝ := fun h ω =>
      ∑ p ∈ Ppart, (gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ)) * Real.cos (h * Real.log (p : ℝ)) +
        gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ)) * Real.sin (h * Real.log (p : ℝ)))
    let f6' : ℝ → GlobalSpace → ℝ := fun h ω =>
      ∑ p ∈ Ppart, (gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ)) * (-Real.log (p : ℝ) * Real.sin (h * Real.log (p : ℝ))) +
        gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ)) * (Real.log (p : ℝ) * Real.cos (h * Real.log (p : ℝ))))
    Integrable (fun ω => (f6 0 ω) ^ 2 + ∫ t in (0 : ℝ)..1, (f6' t ω) ^ 2) globalMeasure ∧
    ∫ ω, ((f6 0 ω) ^ 2 + ∫ t in (0 : ℝ)..1, (f6' t ω) ^ 2) ∂globalMeasure ≤ 30 := by
  intro Ppart f6 f6'
  have h0 := ortho_pair_sum_l2_const Ppart
    (fun p ω => gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ)))
    (fun p ω => gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ)))
    (fun _ => 1) (fun _ => 0)
    (fun p _ => (measurable_gGlobal (false, p)).div_const _)
    (fun p _ => (measurable_gGlobal (true, p)).div_const _)
    (fun p hp => (gauss_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).1)
    (fun p hp => (gauss_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).2.1)
    (fun p hp => (gauss_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).2.2.1)
    (fun p hp => (gauss_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).2.2.2.1)
    (fun p _ q _ hne => gauss_pair_indep hne)
  have hd := ortho_pair_sum_l2 Ppart
    (fun p ω => gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ)))
    (fun p ω => gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ)))
    (fun p t => -Real.log (p : ℝ) * Real.sin (t * Real.log (p : ℝ)))
    (fun p t => Real.log (p : ℝ) * Real.cos (t * Real.log (p : ℝ)))
    (fun p => (Real.log (p : ℝ)) ^ 2)
    (fun p _ => (measurable_gGlobal (false, p)).div_const _)
    (fun p _ => (measurable_gGlobal (true, p)).div_const _)
    (fun p hp => (gauss_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).1)
    (fun p hp => (gauss_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).2.1)
    (fun p hp => (gauss_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).2.2.1)
    (fun p hp => (gauss_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).2.2.2.1)
    (fun p _ q _ hne => gauss_pair_indep hne)
    (fun _ _ => by fun_prop) (fun _ _ => by fun_prop)
    (fun p _ t _ => by nlinarith [Real.cos_sq_add_sin_sq (t * Real.log (p : ℝ))])
  have hf60 : (fun ω => (f6 0 ω) ^ 2) = fun ω =>
      (∑ p ∈ Ppart, (gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ)) * 1 +
        gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ)) * 0)) ^ 2 := by
    ext ω; dsimp only [f6]; simp
  have hf60_int : Integrable (fun ω => (f6 0 ω) ^ 2) globalMeasure := by rw [hf60]; exact h0.1
  refine ⟨hf60_int.add hd.1, ?_⟩
  rw [integral_add hf60_int hd.1, hf60]
  calc _ ≤ (∑ p ∈ Ppart, ((1 : ℝ) ^ 2 + (0 : ℝ) ^ 2) * ((1 : ℝ) / (p : ℝ))) +
        (∑ p ∈ Ppart, (Real.log (p : ℝ)) ^ 2 * ((1 : ℝ) / (p : ℝ))) := by
        have h1 := h0.2
        have h2 := hd.2
        have hr1 : ∑ p ∈ Ppart, ((1 : ℝ) ^ 2 + (0 : ℝ) ^ 2) *
            ∫ ω, ((gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ))) ^ 2 +
              (gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ))) ^ 2) ∂globalMeasure =
            ∑ p ∈ Ppart, ((1 : ℝ) ^ 2 + (0 : ℝ) ^ 2) * ((1 : ℝ) / (p : ℝ)) :=
          Finset.sum_congr rfl fun p hp => by
            rw [(gauss_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).2.2.2.2]
        have hr2 : ∑ p ∈ Ppart, (Real.log (p : ℝ)) ^ 2 *
            ∫ ω, ((gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ))) ^ 2 +
              (gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ))) ^ 2) ∂globalMeasure =
            ∑ p ∈ Ppart, (Real.log (p : ℝ)) ^ 2 * ((1 : ℝ) / (p : ℝ)) :=
          Finset.sum_congr rfl fun p hp => by
            rw [(gauss_term_moments p (by have := (Finset.mem_filter.mp hp).2.1; omega)).2.2.2.2]
        linarith
    _ = ∑ p ∈ Ppart, (1 + (Real.log (p : ℝ)) ^ 2) * ((1 : ℝ) / (p : ℝ)) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ => by ring
    _ ≤ 30 := partial_block_var_weighted_le N

-- Master uniform L^2 Sobolev bound on D_T = X_T - Y_T
private lemma sobolev_diff_l2_uniform (T : ℝ) :
    let P_all := (Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime
    let D : ℝ → GlobalSpace → ℝ := fun h ω =>
      (∑ p ∈ P_all, Real.cos (thetaGlobal p ω - h * Real.log (p : ℝ)) / Real.sqrt (p : ℝ)) -
      (∑ p ∈ P_all, (gGlobal (false, p) ω * Real.cos (h * Real.log (p : ℝ)) +
        gGlobal (true, p) ω * Real.sin (h * Real.log (p : ℝ))) / Real.sqrt (2 * (p : ℝ)))
    let D' : ℝ → GlobalSpace → ℝ := fun h ω =>
      (∑ p ∈ P_all, (Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) * (-Real.log (p : ℝ) * Real.sin (h * Real.log (p : ℝ))) +
        Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) * (Real.log (p : ℝ) * Real.cos (h * Real.log (p : ℝ))))) -
      (∑ p ∈ P_all, (gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ)) * (-Real.log (p : ℝ) * Real.sin (h * Real.log (p : ℝ))) +
        gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ)) * (Real.log (p : ℝ) * Real.cos (h * Real.log (p : ℝ)))))
    (∀ ω h, HasDerivAt (fun t => D t ω) (D' h ω) h) ∧
    (∀ ω, Continuous (fun t => D' t ω)) ∧
    ∃ H : GlobalSpace → ℝ,
      (∀ ω, 0 ≤ H ω) ∧
      Integrable H globalMeasure ∧
      ∫ ω, H ω ∂globalMeasure ≤ (2 * 10 ^ 22 : ℝ) ∧
      ∀ ω, 2 * ((D 0 ω) ^ 2 + ∫ t in (0 : ℝ)..1, (D' t ω) ^ 2) ≤ H ω := by
  intro P_all D D'
  let N := ⌊T⌋₊
  let P2 := P_all.filter (fun p => p < 3)
  let Pfull := P_all.filter (fun p => 3 ≤ p ∧ keyLt (blockKey p) (blockKey N))
  let Ppart := P_all.filter (fun p => 3 ≤ p ∧ ¬keyLt (blockKey p) (blockKey N))
  let B := (fullBlocks N).filter (fun kj => isCoupledBlock (Sum.inr kj) = true)
  -- Define the 6 component processes and their derivatives
  let f1 : ℝ → GlobalSpace → ℝ := fun h ω =>
    ∑ p ∈ P2, ((Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) -
        gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ))) * Real.cos (h * Real.log (p : ℝ)) +
      (Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) -
        gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ))) * Real.sin (h * Real.log (p : ℝ)))
  let f1' : ℝ → GlobalSpace → ℝ := fun h ω =>
    ∑ p ∈ P2, ((Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) -
        gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ))) * (-Real.log (p : ℝ) * Real.sin (h * Real.log (p : ℝ))) +
      (Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) -
        gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ))) * (Real.log (p : ℝ) * Real.cos (h * Real.log (p : ℝ))))
  let f2 : ℝ → GlobalSpace → ℝ := fun h ω =>
    ∑ kj ∈ B, (((ZLocal (Sum.inr kj) (ω (Sum.inr kj))).1 - (WLocal (Sum.inr kj) (ω (Sum.inr kj))).1) *
        Real.cos (h * anchor kj.1 kj.2) +
      ((ZLocal (Sum.inr kj) (ω (Sum.inr kj))).2 - (WLocal (Sum.inr kj) (ω (Sum.inr kj))).2) *
        Real.sin (h * anchor kj.1 kj.2))
  let f2' : ℝ → GlobalSpace → ℝ := fun h ω =>
    ∑ kj ∈ B, (((ZLocal (Sum.inr kj) (ω (Sum.inr kj))).1 - (WLocal (Sum.inr kj) (ω (Sum.inr kj))).1) *
        (-anchor kj.1 kj.2 * Real.sin (h * anchor kj.1 kj.2)) +
      ((ZLocal (Sum.inr kj) (ω (Sum.inr kj))).2 - (WLocal (Sum.inr kj) (ω (Sum.inr kj))).2) *
        (anchor kj.1 kj.2 * Real.cos (h * anchor kj.1 kj.2)))
  let f3 : ℝ → GlobalSpace → ℝ := fun h ω =>
    ∑ p ∈ Pfull, (Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) *
        (Real.cos (h * Real.log (p : ℝ)) - Real.cos (h * anchor (blockK p) (blockJ p))) +
      Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) *
        (Real.sin (h * Real.log (p : ℝ)) - Real.sin (h * anchor (blockK p) (blockJ p))))
  let f3' : ℝ → GlobalSpace → ℝ := fun h ω =>
    ∑ p ∈ Pfull, (Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) *
        (-Real.log (p : ℝ) * Real.sin (h * Real.log (p : ℝ)) +
          anchor (blockK p) (blockJ p) * Real.sin (h * anchor (blockK p) (blockJ p))) +
      Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) *
        (Real.log (p : ℝ) * Real.cos (h * Real.log (p : ℝ)) -
          anchor (blockK p) (blockJ p) * Real.cos (h * anchor (blockK p) (blockJ p))))
  let f4 : ℝ → GlobalSpace → ℝ := fun h ω =>
    ∑ p ∈ Pfull, (gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ)) *
        (Real.cos (h * Real.log (p : ℝ)) - Real.cos (h * anchor (blockK p) (blockJ p))) +
      gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ)) *
        (Real.sin (h * Real.log (p : ℝ)) - Real.sin (h * anchor (blockK p) (blockJ p))))
  let f4' : ℝ → GlobalSpace → ℝ := fun h ω =>
    ∑ p ∈ Pfull, (gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ)) *
        (-Real.log (p : ℝ) * Real.sin (h * Real.log (p : ℝ)) +
          anchor (blockK p) (blockJ p) * Real.sin (h * anchor (blockK p) (blockJ p))) +
      gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ)) *
        (Real.log (p : ℝ) * Real.cos (h * Real.log (p : ℝ)) -
          anchor (blockK p) (blockJ p) * Real.cos (h * anchor (blockK p) (blockJ p))))
  let f5 : ℝ → GlobalSpace → ℝ := fun h ω =>
    ∑ p ∈ Ppart, (Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) * Real.cos (h * Real.log (p : ℝ)) +
      Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) * Real.sin (h * Real.log (p : ℝ)))
  let f5' : ℝ → GlobalSpace → ℝ := fun h ω =>
    ∑ p ∈ Ppart, (Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) * (-Real.log (p : ℝ) * Real.sin (h * Real.log (p : ℝ))) +
      Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) * (Real.log (p : ℝ) * Real.cos (h * Real.log (p : ℝ))))
  let f6 : ℝ → GlobalSpace → ℝ := fun h ω =>
    ∑ p ∈ Ppart, (gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ)) * Real.cos (h * Real.log (p : ℝ)) +
      gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ)) * Real.sin (h * Real.log (p : ℝ)))
  let f6' : ℝ → GlobalSpace → ℝ := fun h ω =>
    ∑ p ∈ Ppart, (gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ)) * (-Real.log (p : ℝ) * Real.sin (h * Real.log (p : ℝ))) +
      gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ)) * (Real.log (p : ℝ) * Real.cos (h * Real.log (p : ℝ))))
  -- Derivative & continuity of D
  have hD_deriv : ∀ ω h, HasDerivAt (fun t => D t ω) (D' h ω) h := fun ω h => by
    have hX : HasDerivAt (fun t => ∑ p ∈ P_all, Real.cos (thetaGlobal p ω - t * Real.log (p : ℝ)) / Real.sqrt (p : ℝ))
        (∑ p ∈ P_all, (Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) * (-Real.log (p : ℝ) * Real.sin (h * Real.log (p : ℝ))) +
          Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) * (Real.log (p : ℝ) * Real.cos (h * Real.log (p : ℝ))))) h := by
      have heq : (fun t => ∑ p ∈ P_all, Real.cos (thetaGlobal p ω - t * Real.log (p : ℝ)) / Real.sqrt (p : ℝ)) =
          fun t => ∑ p ∈ P_all, (Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) * Real.cos (t * Real.log (p : ℝ)) +
            Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) * Real.sin (t * Real.log (p : ℝ))) := by
        ext t; refine Finset.sum_congr rfl fun p _ => ?_; rw [Real.cos_sub]; ring
      rw [heq]
      refine HasDerivAt.fun_sum fun p _ => ?_
      have hl : HasDerivAt (fun t : ℝ => t * Real.log (p : ℝ)) (Real.log (p : ℝ)) h := by
        simpa using (hasDerivAt_id h).mul_const (Real.log (p : ℝ))
      exact hasDerivAt_eq
        ((hl.cos.const_mul (Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ))).add
          (hl.sin.const_mul (Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ)))) (by ring)
    have hY : HasDerivAt (fun t => ∑ p ∈ P_all, (gGlobal (false, p) ω * Real.cos (t * Real.log (p : ℝ)) +
          gGlobal (true, p) ω * Real.sin (t * Real.log (p : ℝ))) / Real.sqrt (2 * (p : ℝ)))
        (∑ p ∈ P_all, (gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ)) * (-Real.log (p : ℝ) * Real.sin (h * Real.log (p : ℝ))) +
          gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ)) * (Real.log (p : ℝ) * Real.cos (h * Real.log (p : ℝ))))) h := by
      have heq : (fun t => ∑ p ∈ P_all, (gGlobal (false, p) ω * Real.cos (t * Real.log (p : ℝ)) +
            gGlobal (true, p) ω * Real.sin (t * Real.log (p : ℝ))) / Real.sqrt (2 * (p : ℝ))) =
          fun t => ∑ p ∈ P_all, (gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ)) * Real.cos (t * Real.log (p : ℝ)) +
            gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ)) * Real.sin (t * Real.log (p : ℝ))) := by
        ext t; refine Finset.sum_congr rfl fun p _ => by ring
      rw [heq]
      refine HasDerivAt.fun_sum fun p _ => ?_
      have hl : HasDerivAt (fun t : ℝ => t * Real.log (p : ℝ)) (Real.log (p : ℝ)) h := by
        simpa using (hasDerivAt_id h).mul_const (Real.log (p : ℝ))
      exact hasDerivAt_eq
        ((hl.cos.const_mul (gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ)))).add
          (hl.sin.const_mul (gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ))))) (by ring)
    exact hX.sub hY
  have hD'_cont : ∀ ω, Continuous (fun t => D' t ω) := fun ω => by
    dsimp only [D']; fun_prop
  refine ⟨hD_deriv, hD'_cont, ?_⟩
  -- Algebraic partition of P_all = P2 ⊔ Pfull ⊔ Ppart
  have hpart_sum : ∀ (g : ℕ → ℝ),
      ∑ p ∈ P_all, g p = (∑ p ∈ P2, g p) + (∑ p ∈ Pfull, g p) + (∑ p ∈ Ppart, g p) := fun g => by
    have h1 := (Finset.sum_filter_add_sum_filter_not P_all (fun p => p < 3) g).symm
    have h2 : P_all.filter (fun p => ¬p < 3) = P_all.filter (fun p => 3 ≤ p) := by
      ext p; simp only [Finset.mem_filter, not_lt]
    have h3 := (Finset.sum_filter_add_sum_filter_not (P_all.filter (fun p => 3 ≤ p))
      (fun p => keyLt (blockKey p) (blockKey N)) g).symm
    have h4 : (P_all.filter (fun p => 3 ≤ p)).filter (fun p => keyLt (blockKey p) (blockKey N)) = Pfull := by
      ext p; simp only [Pfull, Finset.mem_filter, and_assoc]
    have h5 : (P_all.filter (fun p => 3 ≤ p)).filter (fun p => ¬keyLt (blockKey p) (blockKey N)) = Ppart := by
      ext p; simp only [Ppart, Finset.mem_filter, and_assoc]
    rw [h1, h2, h3, h4, h5]; ring
  -- Bridge Pfull anchor-frozen sums to block sums over B
  have hfull_to_B : ∀ (α β : ℕ × ℕ → ℝ) (ω : GlobalSpace),
      ∑ p ∈ Pfull,
        ((Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) - gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ))) *
          α (blockKey p) +
         (Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) - gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ))) *
          β (blockKey p)) =
      ∑ kj ∈ B, (((ZLocal (Sum.inr kj) (ω (Sum.inr kj))).1 - (WLocal (Sum.inr kj) (ω (Sum.inr kj))).1) * α kj +
        ((ZLocal (Sum.inr kj) (ω (Sum.inr kj))).2 - (WLocal (Sum.inr kj) (ω (Sum.inr kj))).2) * β kj) := by
    intro α β ω
    have hPfull_eq : Pfull = (fullBlocks N).biUnion (fun kj => blockMembers (Sum.inr kj)) :=
      fullPrimes_eq_biUnion N
    rw [hPfull_eq, Finset.sum_biUnion (blockMembers_pairwiseDisjoint (fullBlocks N))]
    have hblock_eq : ∀ kj ∈ fullBlocks N,
        ∑ p ∈ blockMembers (Sum.inr kj),
          ((Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) - gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ))) *
            α (blockKey p) +
           (Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) - gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ))) *
            β (blockKey p)) =
        ((ZLocal (Sum.inr kj) (ω (Sum.inr kj))).1 - (WLocal (Sum.inr kj) (ω (Sum.inr kj))).1) * α kj +
        ((ZLocal (Sum.inr kj) (ω (Sum.inr kj))).2 - (WLocal (Sum.inr kj) (ω (Sum.inr kj))).2) * β kj := fun kj _ => by
      rw [← Finset.sum_coe_sort (blockMembers (Sum.inr kj))]
      have hterm : ∀ p : Elem (Sum.inr kj),
          (Real.cos (thetaGlobal p.1 ω) / Real.sqrt (p.1 : ℝ) - gGlobal (false, p.1) ω / Real.sqrt (2 * (p.1 : ℝ))) *
            α (blockKey p.1) +
          (Real.sin (thetaGlobal p.1 ω) / Real.sqrt (p.1 : ℝ) - gGlobal (true, p.1) ω / Real.sqrt (2 * (p.1 : ℝ))) *
            β (blockKey p.1) =
          (Real.cos (thetaLocal (Sum.inr kj) p (ω (Sum.inr kj))) / Real.sqrt (p.1 : ℝ) -
            gLocal (Sum.inr kj) (false, p) (ω (Sum.inr kj)) / Real.sqrt (2 * (p.1 : ℝ))) * α kj +
          (Real.sin (thetaLocal (Sum.inr kj) p (ω (Sum.inr kj))) / Real.sqrt (p.1 : ℝ) -
            gLocal (Sum.inr kj) (true, p) (ω (Sum.inr kj)) / Real.sqrt (2 * (p.1 : ℝ))) * β kj := fun p => by
        have hown : owner p.1 = Sum.inr kj := (mem_blockMembers_iff (Sum.inr kj) p.1).mp p.2
        have hkey : blockKey p.1 = kj := (block_elem_prime_ge_three p).2.2
        have hth : thetaGlobal p.1 ω = thetaLocal (Sum.inr kj) p (ω (Sum.inr kj)) := by
          unfold thetaGlobal
          have hgen : ∀ (b' : BlockId) (hb' : p.1 ∈ blockMembers b'), b' = Sum.inr kj →
              thetaLocal b' ⟨p.1, hb'⟩ (ω b') = thetaLocal (Sum.inr kj) p (ω (Sum.inr kj)) := by
            rintro _ _ rfl; rfl
          exact hgen (owner p.1) (mem_blockMembers_owner p.1) hown
        have hg0 : gGlobal (false, p.1) ω = gLocal (Sum.inr kj) (false, p) (ω (Sum.inr kj)) := by
          unfold gGlobal
          have hgen : ∀ (b' : BlockId) (hb' : p.1 ∈ blockMembers b'), b' = Sum.inr kj →
              gLocal b' (false, ⟨p.1, hb'⟩) (ω b') = gLocal (Sum.inr kj) (false, p) (ω (Sum.inr kj)) := by
            rintro _ _ rfl; rfl
          exact hgen (owner p.1) (mem_blockMembers_owner p.1) hown
        have hg1 : gGlobal (true, p.1) ω = gLocal (Sum.inr kj) (true, p) (ω (Sum.inr kj)) := by
          unfold gGlobal
          have hgen : ∀ (b' : BlockId) (hb' : p.1 ∈ blockMembers b'), b' = Sum.inr kj →
              gLocal b' (true, ⟨p.1, hb'⟩) (ω b') = gLocal (Sum.inr kj) (true, p) (ω (Sum.inr kj)) := by
            rintro _ _ rfl; rfl
          exact hgen (owner p.1) (mem_blockMembers_owner p.1) hown
        rw [hth, hg0, hg1, hkey]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib]
      rfl
    rw [Finset.sum_congr rfl hblock_eq]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun kj hkj hnot => ?_
    have hne_f : ¬(blockMembers (Sum.inr kj)).Nonempty := by
      simp only [B, Finset.mem_filter, isCoupledBlock, decide_eq_true_eq] at hnot
      exact fun h => hnot ⟨hkj, h⟩
    have hZ0 : ZLocal (Sum.inr kj) (ω (Sum.inr kj)) = (0, 0) := by
      unfold ZLocal
      ext <;> dsimp only <;> apply Finset.sum_eq_zero <;> intro p _ <;>
        exact False.elim (hne_f ⟨p.1, p.2⟩)
    have hW0 : WLocal (Sum.inr kj) (ω (Sum.inr kj)) = (0, 0) := by
      unfold WLocal
      ext <;> dsimp only <;> apply Finset.sum_eq_zero <;> intro p _ <;>
        exact False.elim (hne_f ⟨p.1, p.2⟩)
    rw [hZ0, hW0]; simp
  -- Verify D = f1 + f2 + f3 - f4 + f5 - f6 and D' = f1' + f2' + f3' - f4' + f5' - f6'
  have hD_decomp : ∀ h ω, D h ω = f1 h ω + f2 h ω + f3 h ω - f4 h ω + f5 h ω - f6 h ω := fun h ω => by
    have hD_rew : D h ω = ∑ p ∈ P_all,
        ((Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) - gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ))) *
          Real.cos (h * Real.log (p : ℝ)) +
         (Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) - gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ))) *
          Real.sin (h * Real.log (p : ℝ))) := by
      dsimp only [D]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_; rw [Real.cos_sub]; ring
    rw [hD_rew, hpart_sum]
    have hfull_eq : ∑ p ∈ Pfull,
        ((Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) - gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ))) *
          Real.cos (h * Real.log (p : ℝ)) +
         (Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) - gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ))) *
          Real.sin (h * Real.log (p : ℝ))) = f2 h ω + f3 h ω - f4 h ω := by
      have hB := hfull_to_B (fun kj => Real.cos (h * anchor kj.1 kj.2))
        (fun kj => Real.sin (h * anchor kj.1 kj.2)) ω
      dsimp only [f2, f3, f4]; rw [← hB]
      have hsub : ∑ p ∈ Pfull,
          ((Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) - gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ))) *
            Real.cos (h * Real.log (p : ℝ)) +
           (Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) - gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ))) *
            Real.sin (h * Real.log (p : ℝ))) -
          ∑ p ∈ Pfull,
          ((Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) - gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ))) *
            Real.cos (h * anchor (blockK p) (blockJ p)) +
           (Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) - gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ))) *
            Real.sin (h * anchor (blockK p) (blockJ p))) =
          (∑ p ∈ Pfull, (Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) *
              (Real.cos (h * Real.log (p : ℝ)) - Real.cos (h * anchor (blockK p) (blockJ p))) +
            Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) *
              (Real.sin (h * Real.log (p : ℝ)) - Real.sin (h * anchor (blockK p) (blockJ p))))) -
          (∑ p ∈ Pfull, (gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ)) *
              (Real.cos (h * Real.log (p : ℝ)) - Real.cos (h * anchor (blockK p) (blockJ p))) +
            gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ)) *
              (Real.sin (h * Real.log (p : ℝ)) - Real.sin (h * anchor (blockK p) (blockJ p))))) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      dsimp only [blockKey]
      linarith
    have hpart_eq : ∑ p ∈ Ppart,
        ((Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) - gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ))) *
          Real.cos (h * Real.log (p : ℝ)) +
         (Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) - gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ))) *
          Real.sin (h * Real.log (p : ℝ))) = f5 h ω - f6 h ω := by
      dsimp only [f5, f6]; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hfull_eq, hpart_eq]; dsimp only [f1]; ring
  have hD'_decomp : ∀ h ω, D' h ω = f1' h ω + f2' h ω + f3' h ω - f4' h ω + f5' h ω - f6' h ω := fun h ω => by
    have hD'_rew : D' h ω = ∑ p ∈ P_all,
        ((Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) - gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ))) *
          (-Real.log (p : ℝ) * Real.sin (h * Real.log (p : ℝ))) +
         (Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) - gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ))) *
          (Real.log (p : ℝ) * Real.cos (h * Real.log (p : ℝ)))) := by
      dsimp only [D']; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hD'_rew, hpart_sum]
    have hfull_eq : ∑ p ∈ Pfull,
        ((Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) - gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ))) *
          (-Real.log (p : ℝ) * Real.sin (h * Real.log (p : ℝ))) +
         (Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) - gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ))) *
          (Real.log (p : ℝ) * Real.cos (h * Real.log (p : ℝ)))) = f2' h ω + f3' h ω - f4' h ω := by
      have hB := hfull_to_B (fun kj => -anchor kj.1 kj.2 * Real.sin (h * anchor kj.1 kj.2))
        (fun kj => anchor kj.1 kj.2 * Real.cos (h * anchor kj.1 kj.2)) ω
      dsimp only [f2', f3', f4']; rw [← hB]
      have hsub : ∑ p ∈ Pfull,
          ((Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) - gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ))) *
            (-Real.log (p : ℝ) * Real.sin (h * Real.log (p : ℝ))) +
           (Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) - gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ))) *
            (Real.log (p : ℝ) * Real.cos (h * Real.log (p : ℝ)))) -
          ∑ p ∈ Pfull,
          ((Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) - gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ))) *
            (-anchor (blockK p) (blockJ p) * Real.sin (h * anchor (blockK p) (blockJ p))) +
           (Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) - gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ))) *
            (anchor (blockK p) (blockJ p) * Real.cos (h * anchor (blockK p) (blockJ p)))) =
          (∑ p ∈ Pfull, (Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) *
              (-Real.log (p : ℝ) * Real.sin (h * Real.log (p : ℝ)) +
                anchor (blockK p) (blockJ p) * Real.sin (h * anchor (blockK p) (blockJ p))) +
            Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) *
              (Real.log (p : ℝ) * Real.cos (h * Real.log (p : ℝ)) -
                anchor (blockK p) (blockJ p) * Real.cos (h * anchor (blockK p) (blockJ p))))) -
          (∑ p ∈ Pfull, (gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ)) *
              (-Real.log (p : ℝ) * Real.sin (h * Real.log (p : ℝ)) +
                anchor (blockK p) (blockJ p) * Real.sin (h * anchor (blockK p) (blockJ p))) +
            gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ)) *
              (Real.log (p : ℝ) * Real.cos (h * Real.log (p : ℝ)) -
                anchor (blockK p) (blockJ p) * Real.cos (h * anchor (blockK p) (blockJ p))))) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => by ring
      dsimp only [blockKey]
      linarith
    have hpart_eq : ∑ p ∈ Ppart,
        ((Real.cos (thetaGlobal p ω) / Real.sqrt (p : ℝ) - gGlobal (false, p) ω / Real.sqrt (2 * (p : ℝ))) *
          (-Real.log (p : ℝ) * Real.sin (h * Real.log (p : ℝ))) +
         (Real.sin (thetaGlobal p ω) / Real.sqrt (p : ℝ) - gGlobal (true, p) ω / Real.sqrt (2 * (p : ℝ))) *
          (Real.log (p : ℝ) * Real.cos (h * Real.log (p : ℝ)))) = f5' h ω - f6' h ω := by
      dsimp only [f5', f6']; rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hfull_eq, hpart_eq]; dsimp only [f1']; ring
  -- L^2 bounds for all 6 terms
  have hb1 := prime_two_term_l2_bound N
  have hb2 := delta_term_l2_bound N
  have hb3 := phase_freeze_theta_l2 N
  have hb4 := phase_freeze_gauss_l2 N
  have hb5 := partial_theta_l2 N
  have hb6 := partial_gauss_l2 N
  -- Combine all 6 bounds into dominating random variable H
  let H1 : GlobalSpace → ℝ := fun ω => (f1 0 ω) ^ 2 + ∫ t in (0 : ℝ)..1, (f1' t ω) ^ 2
  let H2 : GlobalSpace → ℝ := fun ω => (f2 0 ω) ^ 2 + ∫ t in (0 : ℝ)..1, (f2' t ω) ^ 2
  let H3 : GlobalSpace → ℝ := fun ω => (f3 0 ω) ^ 2 + ∫ t in (0 : ℝ)..1, (f3' t ω) ^ 2
  let H4 : GlobalSpace → ℝ := fun ω => (f4 0 ω) ^ 2 + ∫ t in (0 : ℝ)..1, (f4' t ω) ^ 2
  let H5 : GlobalSpace → ℝ := fun ω => (f5 0 ω) ^ 2 + ∫ t in (0 : ℝ)..1, (f5' t ω) ^ 2
  let H6 : GlobalSpace → ℝ := fun ω => (f6 0 ω) ^ 2 + ∫ t in (0 : ℝ)..1, (f6' t ω) ^ 2
  refine ⟨fun ω => 12 * (H1 ω + H2 ω + H3 ω + H4 ω + H5 ω + H6 ω), ?_, ?_, ?_, ?_⟩
  · intro ω
    have hnn : ∀ (g : ℝ → ℝ) (a : ℝ), 0 ≤ a ^ 2 + ∫ t in (0 : ℝ)..1, (g t) ^ 2 := fun g a =>
      add_nonneg (sq_nonneg a) (intervalIntegral.integral_nonneg zero_le_one fun _ _ => sq_nonneg _)
    have := hnn (fun t => f1' t ω) (f1 0 ω)
    have := hnn (fun t => f2' t ω) (f2 0 ω)
    have := hnn (fun t => f3' t ω) (f3 0 ω)
    have := hnn (fun t => f4' t ω) (f4 0 ω)
    have := hnn (fun t => f5' t ω) (f5 0 ω)
    have := hnn (fun t => f6' t ω) (f6 0 ω)
    dsimp only [H1, H2, H3, H4, H5, H6]; linarith
  · exact (((((hb1.1.add hb2.1).add hb3.1).add hb4.1).add hb5.1).add hb6.1).const_mul 12
  · have h12 : Integrable (fun ω => H1 ω + H2 ω) globalMeasure := hb1.1.add hb2.1
    have h13 : Integrable (fun ω => H1 ω + H2 ω + H3 ω) globalMeasure := h12.add hb3.1
    have h14 : Integrable (fun ω => H1 ω + H2 ω + H3 ω + H4 ω) globalMeasure := h13.add hb4.1
    have h15 : Integrable (fun ω => H1 ω + H2 ω + H3 ω + H4 ω + H5 ω) globalMeasure := h14.add hb5.1
    rw [integral_const_mul, integral_add h15 hb6.1, integral_add h14 hb5.1,
      integral_add h13 hb4.1, integral_add h12 hb3.1, integral_add hb1.1 hb2.1]
    have h1' := hb1.2; have h2' := hb2.2; have h3' := hb3.2
    have h4' := hb4.2; have h5' := hb5.2; have h6' := hb6.2
    dsimp only [H1, H2, H3, H4, H5, H6]
    linarith
  · intro ω
    have hsq6 : ∀ a1 a2 a3 a4 a5 a6 : ℝ,
        (a1 + a2 + a3 - a4 + a5 - a6) ^ 2 ≤ 6 * (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2 + a5 ^ 2 + a6 ^ 2) :=
      fun a1 a2 a3 a4 a5 a6 => by
        nlinarith [sq_nonneg (a1 - a2), sq_nonneg (a1 - a3), sq_nonneg (a1 + a4),
          sq_nonneg (a1 - a5), sq_nonneg (a1 + a6), sq_nonneg (a2 - a3), sq_nonneg (a2 + a4),
          sq_nonneg (a2 - a5), sq_nonneg (a2 + a6), sq_nonneg (a3 + a4), sq_nonneg (a3 - a5),
          sq_nonneg (a3 + a6), sq_nonneg (a4 + a5), sq_nonneg (a4 - a6), sq_nonneg (a5 + a6)]
    have h0_le : (D 0 ω) ^ 2 ≤ 6 * ((f1 0 ω) ^ 2 + (f2 0 ω) ^ 2 + (f3 0 ω) ^ 2 +
        (f4 0 ω) ^ 2 + (f5 0 ω) ^ 2 + (f6 0 ω) ^ 2) := by
      rw [hD_decomp 0 ω]; exact hsq6 _ _ _ _ _ _
    have hc1 : IntervalIntegrable (fun t => (f1' t ω) ^ 2) volume 0 1 :=
      (by dsimp only [f1']; fun_prop : Continuous _).intervalIntegrable 0 1
    have hc2 : IntervalIntegrable (fun t => (f2' t ω) ^ 2) volume 0 1 :=
      (by dsimp only [f2']; fun_prop : Continuous _).intervalIntegrable 0 1
    have hc3 : IntervalIntegrable (fun t => (f3' t ω) ^ 2) volume 0 1 :=
      (by dsimp only [f3']; fun_prop : Continuous _).intervalIntegrable 0 1
    have hc4 : IntervalIntegrable (fun t => (f4' t ω) ^ 2) volume 0 1 :=
      (by dsimp only [f4']; fun_prop : Continuous _).intervalIntegrable 0 1
    have hc5 : IntervalIntegrable (fun t => (f5' t ω) ^ 2) volume 0 1 :=
      (by dsimp only [f5']; fun_prop : Continuous _).intervalIntegrable 0 1
    have hc6 : IntervalIntegrable (fun t => (f6' t ω) ^ 2) volume 0 1 :=
      (by dsimp only [f6']; fun_prop : Continuous _).intervalIntegrable 0 1
    have hint_le : ∫ t in (0 : ℝ)..1, (D' t ω) ^ 2 ≤
        6 * ((∫ t in (0 : ℝ)..1, (f1' t ω) ^ 2) + (∫ t in (0 : ℝ)..1, (f2' t ω) ^ 2) +
          (∫ t in (0 : ℝ)..1, (f3' t ω) ^ 2) + (∫ t in (0 : ℝ)..1, (f4' t ω) ^ 2) +
          (∫ t in (0 : ℝ)..1, (f5' t ω) ^ 2) + (∫ t in (0 : ℝ)..1, (f6' t ω) ^ 2)) := by
      have h12 : IntervalIntegrable (fun t => (f1' t ω) ^ 2 + (f2' t ω) ^ 2) volume 0 1 := hc1.add hc2
      have h13 : IntervalIntegrable (fun t => (f1' t ω) ^ 2 + (f2' t ω) ^ 2 + (f3' t ω) ^ 2) volume 0 1 := h12.add hc3
      have h14 : IntervalIntegrable (fun t => (f1' t ω) ^ 2 + (f2' t ω) ^ 2 + (f3' t ω) ^ 2 + (f4' t ω) ^ 2) volume 0 1 := h13.add hc4
      have h15 : IntervalIntegrable (fun t => (f1' t ω) ^ 2 + (f2' t ω) ^ 2 + (f3' t ω) ^ 2 + (f4' t ω) ^ 2 + (f5' t ω) ^ 2) volume 0 1 := h14.add hc5
      have hsum_int : IntervalIntegrable (fun t => 6 * ((f1' t ω) ^ 2 + (f2' t ω) ^ 2 +
          (f3' t ω) ^ 2 + (f4' t ω) ^ 2 + (f5' t ω) ^ 2 + (f6' t ω) ^ 2)) volume 0 1 :=
        (h15.add hc6).const_mul 6
      calc ∫ t in (0 : ℝ)..1, (D' t ω) ^ 2
          ≤ ∫ t in (0 : ℝ)..1, 6 * ((f1' t ω) ^ 2 + (f2' t ω) ^ 2 +
              (f3' t ω) ^ 2 + (f4' t ω) ^ 2 + (f5' t ω) ^ 2 + (f6' t ω) ^ 2) :=
            intervalIntegral.integral_mono_on zero_le_one
              (((hD'_cont ω).pow 2).intervalIntegrable 0 1) hsum_int fun t _ => by
                rw [hD'_decomp t ω]; exact hsq6 _ _ _ _ _ _
        _ = 6 * ((∫ t in (0 : ℝ)..1, (f1' t ω) ^ 2) + (∫ t in (0 : ℝ)..1, (f2' t ω) ^ 2) +
              (∫ t in (0 : ℝ)..1, (f3' t ω) ^ 2) + (∫ t in (0 : ℝ)..1, (f4' t ω) ^ 2) +
              (∫ t in (0 : ℝ)..1, (f5' t ω) ^ 2) + (∫ t in (0 : ℝ)..1, (f6' t ω) ^ 2)) := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add h15 hc6,
              intervalIntegral.integral_add h14 hc5, intervalIntegral.integral_add h13 hc4,
              intervalIntegral.integral_add h12 hc3, intervalIntegral.integral_add hc1 hc2]
    dsimp only [H1, H2, H3, H4, H5, H6]
    linarith

private theorem h1_proof : OMA.R_arxiv_1807_04860_R1.H1 := by
  refine ⟨GlobalSpace, ⟨globalMeasure⟩, instIsProbGlobalMeasure, thetaGlobal, gGlobal,
    thetaGlobal_iIndepFun, thetaGlobal_uniform, gGlobal_iIndepFun, gGlobal_hasLaw, ?_⟩
  dsimp only
  intro ε hε
  by_cases hε_top : ε = ⊤
  · refine ⟨1, 0, fun T _ => ?_⟩
    rw [hε_top]; exact le_top
  · let δ := ε.toReal
    have hδ_pos : 0 < δ := ENNReal.toReal_pos hε.ne' hε_top
    let K := Real.sqrt ((2 * 10 ^ 22 : ℝ) / δ) + 1
    have hK_pos : 0 < K := by positivity
    refine ⟨K, 0, fun T _ => ?_⟩
    obtain ⟨hD_deriv, hD'_cont, H, hH_nn, hH_int, hH_bound, hH_dom⟩ := sobolev_diff_l2_uniform T
    let P_all := (Finset.range (⌊T⌋₊ + 1)).filter Nat.Prime
    have hsub : {ω : GlobalSpace |
        K < |OMA.S_arxiv_1807_04860.M (fun p => thetaGlobal p ω) T -
          sSup ((fun h : ℝ => ∑ p ∈ P_all,
            (gGlobal (false, p) ω * Real.cos (h * Real.log (p : ℝ)) +
              gGlobal (true, p) ω * Real.sin (h * Real.log (p : ℝ))) / Real.sqrt (2 * (p : ℝ))) ''
            Icc (0 : ℝ) 1)|} ⊆
        {ω : GlobalSpace | K ^ 2 ≤ H ω} := by
      intro ω hω
      show K ^ 2 ≤ H ω
      have hsup_le : |OMA.S_arxiv_1807_04860.M (fun p => thetaGlobal p ω) T -
          sSup ((fun h : ℝ => ∑ p ∈ P_all,
            (gGlobal (false, p) ω * Real.cos (h * Real.log (p : ℝ)) +
              gGlobal (true, p) ω * Real.sin (h * Real.log (p : ℝ))) / Real.sqrt (2 * (p : ℝ))) ''
            Icc (0 : ℝ) 1)| ≤ Real.sqrt (H ω) := by
        unfold OMA.S_arxiv_1807_04860.M OMA.S_arxiv_1807_04860.X
        refine sSup_sub_le_of_bdd (by fun_prop) (by fun_prop) fun h hh => ?_
        have hsob := sobolev_sq_le (hD_deriv ω) (hD'_cont ω) hh
        have hdom := hH_dom ω
        have hsq : ((∑ p ∈ P_all, Real.cos (thetaGlobal p ω - h * Real.log (p : ℝ)) / Real.sqrt (p : ℝ)) -
            (∑ p ∈ P_all, (gGlobal (false, p) ω * Real.cos (h * Real.log (p : ℝ)) +
              gGlobal (true, p) ω * Real.sin (h * Real.log (p : ℝ))) / Real.sqrt (2 * (p : ℝ)))) ^ 2 ≤ H ω := by
          rw [← mul_add] at hsob
          exact le_trans hsob hdom
        exact abs_le_of_sq_le_sq (by rw [Real.sq_sqrt (hH_nn ω)]; exact hsq) (Real.sqrt_nonneg _)
      have hK_lt : K < Real.sqrt (H ω) := lt_of_lt_of_le hω hsup_le
      have hK_sq : K ^ 2 ≤ (Real.sqrt (H ω)) ^ 2 := pow_le_pow_left₀ hK_pos.le hK_lt.le 2
      rwa [Real.sq_sqrt (hH_nn ω)] at hK_sq
    have hmarkov := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hH_nn) hH_int (K ^ 2)
    have hreal_le : globalMeasure.real {ω | K ^ 2 ≤ H ω} ≤ δ := by
      have h1 : K ^ 2 * globalMeasure.real {ω | K ^ 2 ≤ H ω} ≤ (2 * 10 ^ 22 : ℝ) :=
        le_trans hmarkov hH_bound
      have h2 : globalMeasure.real {ω | K ^ 2 ≤ H ω} ≤ (2 * 10 ^ 22 : ℝ) / K ^ 2 :=
        (le_div_iff₀' (by positivity : 0 < K ^ 2)).mpr h1
      have hK2 : (2 * 10 ^ 22 : ℝ) / δ < K ^ 2 := by
        have hs_nn : 0 ≤ Real.sqrt ((2 * 10 ^ 22 : ℝ) / δ) := Real.sqrt_nonneg _
        have hsq : (Real.sqrt ((2 * 10 ^ 22 : ℝ) / δ)) ^ 2 = (2 * 10 ^ 22 : ℝ) / δ :=
          Real.sq_sqrt (by positivity)
        dsimp only [K]; nlinarith
      have hdiv_lt : (2 * 10 ^ 22 : ℝ) / K ^ 2 < δ := by
        rw [div_lt_iff₀ (by positivity : 0 < K ^ 2)]
        have := (div_lt_iff₀ hδ_pos).mp hK2
        nlinarith
      linarith
    have hmeas_le : globalMeasure {ω | K ^ 2 ≤ H ω} ≤ ε := by
      rw [← ENNReal.ofReal_toReal (measure_ne_top globalMeasure _), ← ENNReal.ofReal_toReal hε_top]
      exact ENNReal.ofReal_le_ofReal (by rwa [← Measure.real_def])
    exact le_trans (measure_mono hsub) hmeas_le

end Arxiv180704860H1

theorem OMA.solution : OMA.R_arxiv_1807_04860_R1.H1 :=
  Arxiv180704860H1.h1_proof
