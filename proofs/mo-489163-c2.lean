import OMAStatements.S_mo_489163_c2
import Mathlib

open MeasureTheory ProbabilityTheory Set Filter Topology

namespace OMA.P489163

lemma prod_lt (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] (c x : ℝ)
    (hc : 0 < c) :
    (ν₁.prod ν₂).real {p | p.1 + p.2 / c < x} = ∫ u, ν₂.real (Iio (c * (x - u))) ∂ν₁ := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 / c < x} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  rw [Measure.real, Measure.prod_apply hm, ← integral_toReal
    (measurable_measure_prodMk_left hm).aemeasurable (by simp)]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [Measure.real]
  congr 2
  ext z
  simp only [mem_preimage, mem_ofPred_eq, mem_Iio]
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ hc, mul_comm]

lemma prod_le (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] (c x : ℝ)
    (hc : 0 < c) :
    (ν₁.prod ν₂).real {p | p.1 + p.2 / c ≤ x} = ∫ u, ν₂.real (Iic (c * (x - u))) ∂ν₁ := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 / c ≤ x} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  rw [Measure.real, Measure.prod_apply hm, ← integral_toReal
    (measurable_measure_prodMk_left hm).aemeasurable (by simp)]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [Measure.real]
  congr 2
  ext z
  simp only [mem_preimage, mem_ofPred_eq, mem_Iic]
  rw [← le_sub_iff_add_le', div_le_iff₀ hc, mul_comm]

lemma prod_lt' (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] (c x : ℝ) :
    (ν₁.prod ν₂).real {p | p.1 + p.2 / c < x} = ∫ z, ν₁.real (Iio (x - z / c)) ∂ν₂ := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 / c < x} :=
    measurableSet_lt (by fun_prop) (by fun_prop)
  rw [Measure.real, Measure.prod_apply_symm hm, ← integral_toReal
    (measurable_measure_prodMk_right hm).aemeasurable (by simp)]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [Measure.real]
  congr 2
  ext z
  simp only [mem_preimage, mem_ofPred_eq, mem_Iio]
  rw [← lt_sub_iff_add_lt]

lemma prod_le' (ν₁ ν₂ : Measure ℝ) [IsProbabilityMeasure ν₁] [IsProbabilityMeasure ν₂] (c x : ℝ) :
    (ν₁.prod ν₂).real {p | p.1 + p.2 / c ≤ x} = ∫ z, ν₁.real (Iic (x - z / c)) ∂ν₂ := by
  have hm : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 / c ≤ x} :=
    measurableSet_le (by fun_prop) (by fun_prop)
  rw [Measure.real, Measure.prod_apply_symm hm, ← integral_toReal
    (measurable_measure_prodMk_right hm).aemeasurable (by simp)]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [Measure.real]
  congr 2
  ext z
  simp only [mem_preimage, mem_ofPred_eq, mem_Iic]
  rw [← le_sub_iff_add_le]

/-- The hypothesis of the case `n = 2`, on the law. -/
def Id2 (μ : Measure ℝ) : Prop :=
  (μ.prod μ).map (fun p : ℝ × ℝ => max p.1 p.2) = (μ.prod μ).map (fun p : ℝ × ℝ => p.1 + p.2 / 2)

lemma sq_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Id2 μ) (x : ℝ) :
    μ.real (Iic x) ^ 2 = (μ.prod μ).real {p | p.1 + p.2 / 2 ≤ x} := by
  have h1 := congrArg (fun ν : Measure ℝ => ν.real (Iic x)) h
  rw [map_measureReal_apply (by fun_prop) measurableSet_Iic,
    map_measureReal_apply (by fun_prop) measurableSet_Iic] at h1
  rw [show {p : ℝ × ℝ | p.1 + p.2 / 2 ≤ x} = (fun p : ℝ × ℝ => p.1 + p.2 / 2) ⁻¹' Iic x from rfl,
    ← h1, sq, ← measureReal_prod_prod]
  have e : (Iic x ×ˢ Iic x : Set (ℝ × ℝ)) = (fun p : ℝ × ℝ => max p.1 p.2) ⁻¹' Iic x := by
    ext p
    rw [mem_prod, mem_preimage, mem_Iic, mem_Iic, mem_Iic, max_le_iff]
  rw [e]

lemma sq_lt {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Id2 μ) (x : ℝ) :
    μ.real (Iio x) ^ 2 = (μ.prod μ).real {p | p.1 + p.2 / 2 < x} := by
  have h1 := congrArg (fun ν : Measure ℝ => ν.real (Iio x)) h
  rw [map_measureReal_apply (by fun_prop) measurableSet_Iio,
    map_measureReal_apply (by fun_prop) measurableSet_Iio] at h1
  rw [show {p : ℝ × ℝ | p.1 + p.2 / 2 < x} = (fun p : ℝ × ℝ => p.1 + p.2 / 2) ⁻¹' Iio x from rfl,
    ← h1, sq, ← measureReal_prod_prod]
  have e : (Iio x ×ˢ Iio x : Set (ℝ × ℝ)) = (fun p : ℝ × ℝ => max p.1 p.2) ⁻¹' Iio x := by
    ext p
    rw [mem_prod, mem_preimage, mem_Iio, mem_Iio, mem_Iio, max_lt_iff]
  rw [e]

/-- Step 0: no mass on the negative half line. -/
lemma nonneg_supp {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Id2 μ) : μ (Iio 0) = 0 := by
  have hmono : ∀ x y : ℝ, x ≤ y → μ.real (Iic x) ≤ μ.real (Iic y) := fun x y hxy =>
    measureReal_mono (Iic_subset_Iic.2 hxy)
  have h1 : ∀ x : ℝ, μ.real (Iic (2 / 3 * x)) ≤ μ.real (Iic x) := by
    intro x
    refine le_of_sq_le_sq ?_ measureReal_nonneg
    rw [sq_le h x, sq, ← measureReal_prod_prod]
    refine measureReal_mono ?_
    intro p hp
    have h3 : p.1 ≤ 2 / 3 * x := hp.1
    have h4 : p.2 ≤ 2 / 3 * x := hp.2
    change p.1 + p.2 / 2 ≤ x
    linarith
  have h2 : ∀ x : ℝ, x < 0 → ∀ k : ℕ, μ.real (Iic x) ≤ μ.real (Iic ((3 / 2) ^ k * x)) := by
    intro x hx k
    induction k with
    | zero => simp
    | succ k ih =>
      refine ih.trans ?_
      have := h1 ((3 / 2) ^ (k + 1) * x)
      rwa [show 2 / 3 * ((3 / 2 : ℝ) ^ (k + 1) * x) = (3 / 2) ^ k * x by ring] at this
  have h3 : ∀ x : ℝ, x < 0 → μ.real (Iic x) = 0 := by
    intro x hx
    have ht : Tendsto (fun k : ℕ => (3 / 2 : ℝ) ^ k * x) atTop atBot :=
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).atTop_mul_const_of_neg hx
    have h4 : Tendsto (fun k : ℕ => μ.real (Iic ((3 / 2 : ℝ) ^ k * x))) atTop (𝓝 0) := by
      have := (tendsto_cdf_atBot μ).comp ht
      simpa only [Function.comp_def, cdf_eq_real] using this
    exact le_antisymm (ge_of_tendsto' h4 (h2 x hx)) measureReal_nonneg
  have h5 : Iio (0 : ℝ) = ⋃ n : ℕ, Iic (-(1 / ((n : ℝ) + 1))) := by
    ext x
    simp only [mem_Iio, mem_iUnion, mem_Iic]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < -x by linarith)
      exact ⟨n, by linarith⟩
    · rintro ⟨n, hn⟩
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      linarith
  rw [h5, measure_iUnion_null_iff]
  intro n
  have := h3 (-(1 / ((n : ℝ) + 1))) (by have : 0 < 1 / ((n : ℝ) + 1) := by positivity
                                        linarith)
  rwa [measureReal_eq_zero_iff] at this

lemma ae_nonneg {ν : Measure ℝ} (h : ν (Iio 0) = 0) : ∀ᵐ y ∂ν, 0 ≤ y := by
  rw [ae_iff]; convert h using 2; ext; simp

lemma exp_int {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : ν (Iio 0) = 0) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun y => Real.exp (-t * y)) ν := by
  refine Integrable.of_bound (C := 1) (by fun_prop) ?_
  filter_upwards [ae_nonneg h] with y hy
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  nlinarith

lemma cdf_meas (ν : Measure ℝ) [IsProbabilityMeasure ν] : Measurable (fun x => ν.real (Iic x)) :=
  Monotone.measurable fun _ _ hxy => measureReal_mono (Iic_subset_Iic.2 hxy)

lemma cdfl_meas (ν : Measure ℝ) [IsProbabilityMeasure ν] : Measurable (fun x => ν.real (Iio x)) :=
  Monotone.measurable fun _ _ hxy => measureReal_mono (Iio_subset_Iio hxy)

/-- Laplace transform of the distribution function. -/
lemma laplace_cdf {ν : Measure ℝ} [IsProbabilityMeasure ν] (h : ν (Iio 0) = 0) {t : ℝ}
    (ht : 0 < t) :
    ∫ x in Ioi 0, ν.real (Iic x) * Real.exp (-t * x) = (∫ y, Real.exp (-t * y) ∂ν) / t := by
  have hexp : IntegrableOn (fun x : ℝ => Real.exp (-t * x)) (Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 ht
  have hm : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} := measurableSet_le (by fun_prop) (by fun_prop)
  have hint : Integrable (Function.uncurry fun x y : ℝ =>
      ({p : ℝ × ℝ | p.2 ≤ p.1}).indicator (fun p => Real.exp (-t * p.1)) (x, y))
      ((volume.restrict (Ioi 0)).prod ν) := by
    have h1 : Integrable (fun p : ℝ × ℝ => Real.exp (-t * p.1))
        ((volume.restrict (Ioi 0)).prod ν) := by
      simpa using Integrable.mul_prod (ν := ν) hexp (integrable_const (1 : ℝ))
    exact h1.indicator hm
  have hs := integral_integral_swap hint
  have e1 : ∀ x : ℝ, ∫ y, ({p : ℝ × ℝ | p.2 ≤ p.1}).indicator
      (fun p => Real.exp (-t * p.1)) (x, y) ∂ν = ν.real (Iic x) * Real.exp (-t * x) := by
    intro x
    have : (fun y => ({p : ℝ × ℝ | p.2 ≤ p.1}).indicator (fun p => Real.exp (-t * p.1)) (x, y))
        = (Iic x).indicator fun _ => Real.exp (-t * x) := by
      ext y; simp [indicator]
    rw [this, integral_indicator measurableSet_Iic, setIntegral_const, smul_eq_mul]
  simp only [e1] at hs
  rw [hs, ← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [ae_nonneg h] with y hy
  have : (fun x => ({p : ℝ × ℝ | p.2 ≤ p.1}).indicator (fun p => Real.exp (-t * p.1)) (x, y))
      = (Ici y).indicator fun x => Real.exp (-t * x) := by
    ext x; simp [indicator]
  rw [this, integral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici]
  have h2 : (Ici y ∩ Ioi 0 : Set ℝ) =ᵐ[volume] Ioi y := by
    have h3 : (Ici y : Set ℝ) =ᵐ[volume] Ioi y := Ioi_ae_eq_Ici.symm
    have h4 : (Ioi 0 : Set ℝ) =ᵐ[volume] Ici 0 := Ioi_ae_eq_Ici
    refine (h3.inter (ae_eq_refl _)).trans (Eq.eventuallyEq ?_)
    rw [show Ioi y ∩ Ioi 0 = Ioi y from inter_eq_left.2 (Ioi_subset_Ioi hy)]
  rw [setIntegral_congr_set h2, integral_exp_mul_Ioi (by linarith)]
  rw [neg_div_neg_eq]

/-- The Laplace transform. -/
noncomputable def L (μ : Measure ℝ) (t : ℝ) : ℝ := ∫ y, Real.exp (-t * y) ∂μ

lemma L_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : μ (Iio 0) = 0) {t : ℝ} (ht : 0 ≤ t) :
    0 < L μ t :=
  integral_exp_pos (exp_int h ht)

lemma L_le_one {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : μ (Iio 0) = 0) {t : ℝ} (ht : 0 ≤ t) :
    L μ t ≤ 1 := by
  have := integral_mono_ae (exp_int h ht) (integrable_const (1 : ℝ)) (by
    filter_upwards [ae_nonneg h] with y hy
    rw [Real.exp_le_one_iff]; nlinarith)
  simpa [L] using this

lemma laplace_sq {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Id2 μ) {t : ℝ} (ht : 0 < t) :
    ∫ x in Ioi 0, μ.real (Iic x) ^ 2 * Real.exp (-t * x) = L μ t * L μ (t / 2) / t := by
  have h0 := nonneg_supp h
  let ν := (μ.prod μ).map (fun p : ℝ × ℝ => p.1 + p.2 / 2)
  have : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map (by fun_prop)
  have e1 : ∀ x, ν.real (Iic x) = μ.real (Iic x) ^ 2 := by
    intro x
    rw [sq_le h, map_measureReal_apply (by fun_prop) measurableSet_Iic]; rfl
  have hν : ν (Iio 0) = 0 := by
    have : ν.real (Iio 0) = 0 := by
      rw [map_measureReal_apply (by fun_prop) measurableSet_Iio]
      have := sq_lt h 0
      rw [show (fun p : ℝ × ℝ => p.1 + p.2 / 2) ⁻¹' Iio 0 = {p | p.1 + p.2 / 2 < 0} from rfl, ← this]
      simp [Measure.real, h0]
    rwa [measureReal_eq_zero_iff] at this
  have := laplace_cdf hν ht
  simp only [e1] at this
  rw [this]
  congr 1
  rw [integral_map (by fun_prop) (by fun_prop), L, L, ← integral_prod_mul]
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only
  rw [← Real.exp_add]; congr 1; ring

lemma cdf_exp_int (μ : Measure ℝ) [IsProbabilityMeasure μ] {t : ℝ} (ht : 0 < t) (n : ℕ) :
    IntegrableOn (fun x => μ.real (Iic x) ^ n * Real.exp (-t * x)) (Ioi 0) := by
  have hexp : IntegrableOn (fun x : ℝ => Real.exp (-t * x)) (Ioi 0) :=
    exp_neg_integrableOn_Ioi 0 ht
  refine Integrable.bdd_mul (c := 1) hexp ((cdf_meas μ).pow_const n).aestronglyMeasurable ?_
  refine .of_forall fun x => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_one₀ measureReal_nonneg measureReal_le_one

lemma x_exp_int {t : ℝ} (ht : 0 < t) (n : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ n * Real.exp (-t * x)) (Ioi 0) := by
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := n) (b := t)
    (by have : (0 : ℝ) ≤ n := by positivity
        linarith) one_pos ht
  simpa using this

lemma x_sq_exp {t : ℝ} (ht : 0 < t) :
    ∫ x in Ioi (0 : ℝ), x ^ 2 * Real.exp (-t * x) = 2 / t ^ 3 := by
  have := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (r := t) (by norm_num) ht
  have e : (3 : ℝ) - 1 = ((2 : ℕ) : ℝ) := by norm_num
  rw [e] at this
  simp only [Real.rpow_natCast, neg_mul] at this ⊢
  rw [this, show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
  rw [show ((2 : ℕ) : ℝ) + 1 = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  simp [Nat.factorial]
  ring

/-- Step 1, core: `t L(t)` has no interior maximum. -/
lemma no_max {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Id2 μ) {t T : ℝ} (ht : 0 < t)
    (hT : t < T) (hmax : ∀ s, 0 < s → s ≤ T → s * L μ s ≤ t * L μ t) : False := by
  have h0 := nonneg_supp h
  set F : ℝ → ℝ := fun x => μ.real (Iic x) with hF
  set g := t * L μ t with hg
  have hgpos : 0 < g := mul_pos ht (L_pos h0 ht.le)
  have hI1 : IntegrableOn (fun x => F x * Real.exp (-t * x)) (Ioi 0) := by
    simpa using cdf_exp_int μ ht 1
  have hI2 : IntegrableOn (fun x => F x ^ 2 * Real.exp (-t * x)) (Ioi 0) := cdf_exp_int μ ht 2
  have hJ : IntegrableOn (fun x => F x * (x * Real.exp (-t * x))) (Ioi 0) := by
    have hexp : IntegrableOn (fun x : ℝ => x * Real.exp (-t * x)) (Ioi 0) := by
      simpa using x_exp_int ht 1
    refine Integrable.bdd_mul (c := 1) hexp (cdf_meas μ).aestronglyMeasurable ?_
    refine .of_forall fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    exact measureReal_le_one
  have hX := x_exp_int ht 2
  set J := ∫ x in Ioi 0, F x * (x * Real.exp (-t * x)) with hJdef
  have hH : ∀ s, 0 < s → ∫ x in Ioi 0, F x * Real.exp (-s * x) = s * L μ s / s ^ 2 := by
    intro s hs
    rw [laplace_cdf h0 hs, L]; field_simp
  -- lower bound for J by comparing with nearby parameters
  have hlow : ∀ s, t < s → s ≤ T → g * (s + t) / (t ^ 2 * s ^ 2) ≤ J := by
    intro s hs hsT
    have hs0 : 0 < s := ht.trans hs
    have hIs : IntegrableOn (fun x => F x * Real.exp (-s * x)) (Ioi 0) := by
      simpa using cdf_exp_int μ hs0 1
    have h1 : (∫ x in Ioi 0, F x * Real.exp (-t * x)) - (s - t) * J
        ≤ ∫ x in Ioi 0, F x * Real.exp (-s * x) := by
      rw [hJdef, ← integral_const_mul, ← integral_sub hI1 (hJ.const_mul _)]
      refine integral_mono (hI1.sub (hJ.const_mul _)) hIs fun x => ?_
      simp only
      have hFx : 0 ≤ F x := measureReal_nonneg
      have h2 : Real.exp (-s * x) = Real.exp (-t * x) * Real.exp (-((s - t) * x)) := by
        rw [← Real.exp_add]; congr 1; ring
      have h3 := Real.add_one_le_exp (-((s - t) * x))
      have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg hFx (Real.exp_pos (-t * x)).le)
      rw [h2]; linarith
    rw [hH t ht, hH s hs0] at h1
    have h5 : s * L μ s / s ^ 2 ≤ g / s ^ 2 := by
      gcongr; exact hmax s hs0 hsT
    have h6 : g / t ^ 2 - g / s ^ 2 ≤ (s - t) * J := by linarith
    have h7 : g / t ^ 2 - g / s ^ 2 = (s - t) * (g * (s + t) / (t ^ 2 * s ^ 2)) := by
      field_simp; ring
    rw [h7] at h6
    exact le_of_mul_le_mul_left h6 (by linarith)
  have hJ2 : 2 * g / t ^ 3 ≤ J := by
    have hc : ContinuousAt (fun s : ℝ => g * (s + t) / (t ^ 2 * s ^ 2)) t := by
      refine ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)
    have h1 : Tendsto (fun s : ℝ => g * (s + t) / (t ^ 2 * s ^ 2)) (𝓝[>] t) (𝓝 (2 * g / t ^ 3)) := by
      have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi t))
      convert this using 2
      field_simp; ring
    refine le_of_tendsto h1 ?_
    filter_upwards [Ioc_mem_nhdsGT hT] with s hs
    exact hlow s hs.1 hs.2
  have hq : ∫ x in Ioi 0, F x ^ 2 * Real.exp (-t * x) ≤ 2 * g ^ 2 / t ^ 3 := by
    rw [laplace_sq h ht]
    have h1 := hmax (t / 2) (by positivity) (by linarith)
    have h2 : L μ t * L μ (t / 2) / t = 2 * g * (t / 2 * L μ (t / 2)) / t ^ 3 := by
      rw [hg]; field_simp
    rw [h2]
    have : 2 * g * (t / 2 * L μ (t / 2)) ≤ 2 * g * g := by gcongr
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hsum : ∫ x in Ioi 0, (F x - g * x) ^ 2 * Real.exp (-t * x) ≤ 0 := by
    have e : ∀ x, (F x - g * x) ^ 2 * Real.exp (-t * x) = F x ^ 2 * Real.exp (-t * x)
        - 2 * g * (F x * (x * Real.exp (-t * x))) + g ^ 2 * (x ^ 2 * Real.exp (-t * x)) := by
      intro x; ring
    simp only [e]
    have hA : IntegrableOn (fun x => F x ^ 2 * Real.exp (-t * x)
        - 2 * g * (F x * (x * Real.exp (-t * x)))) (Ioi 0) := hI2.sub (hJ.const_mul _)
    rw [integral_add (f := fun x => F x ^ 2 * Real.exp (-t * x)
        - 2 * g * (F x * (x * Real.exp (-t * x)))) hA (hX.const_mul _),
      integral_sub hI2 (hJ.const_mul _), integral_const_mul, integral_const_mul, x_sq_exp ht]
    have : 2 * g * (2 * g / t ^ 3) ≤ 2 * g * J := by gcongr
    have e2 : 2 * g * (2 * g / t ^ 3) = 2 * (2 * g ^ 2 / t ^ 3) := by ring
    have e3 : g ^ 2 * (2 / t ^ 3) = 2 * g ^ 2 / t ^ 3 := by ring
    linarith
  have hint : IntegrableOn (fun x => (F x - g * x) ^ 2 * Real.exp (-t * x)) (Ioi 0) := by
    have e : (fun x => (F x - g * x) ^ 2 * Real.exp (-t * x)) = fun x => F x ^ 2 * Real.exp (-t * x)
        - 2 * g * (F x * (x * Real.exp (-t * x))) + g ^ 2 * (x ^ 2 * Real.exp (-t * x)) := by
      ext x; ring
    rw [e]
    exact (hI2.sub (hJ.const_mul _)).add (hX.const_mul _)
  have hz := (integral_eq_zero_iff_of_nonneg (fun x => by positivity) hint).1
    (le_antisymm hsum (integral_nonneg fun x => by positivity))
  have hz' : ∀ᵐ x ∂volume.restrict (Ioi (1 / g)), False := by
    have hsub : Ioi (1 / g) ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi (by positivity)
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub hz,
      ae_restrict_mem measurableSet_Ioi] with x hx hx1
    simp only [Pi.zero_apply, mul_eq_zero, (Real.exp_pos _).ne', or_false] at hx
    have h1 : F x = g * x := by
      have := pow_eq_zero_iff (two_ne_zero) |>.1 hx
      linarith
    have h2 : F x ≤ 1 := measureReal_le_one
    have h3 : 1 < g * x := by
      rw [mem_Ioi, div_lt_iff₀ hgpos] at hx1; linarith
    linarith
  rw [ae_iff] at hz'
  simp at hz'

lemma L_cont {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : μ (Iio 0) = 0) :
    ContinuousOn (L μ) (Ici 0) := by
  unfold L
  refine continuousOn_of_dominated (bound := fun _ => 1) (fun t _ => by fun_prop) ?_
    (integrable_const _) (.of_forall fun y => by fun_prop)
  intro t ht
  filter_upwards [ae_nonneg h] with y hy
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  have : 0 ≤ t := ht
  nlinarith

/-- Step 1: `t L(t)` is monotone. -/
lemma g_mono {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Id2 μ) {s T : ℝ} (hs : 0 < s)
    (hsT : s ≤ T) : s * L μ s ≤ T * L μ T := by
  have h0 := nonneg_supp h
  have hT : 0 < T := hs.trans_le hsT
  have hgT : 0 < T * L μ T := mul_pos hT (L_pos h0 hT.le)
  have hgT' : T * L μ T ≤ T := by nlinarith [L_le_one h0 hT.le]
  obtain ⟨t, ht, hm⟩ := (isCompact_Icc (a := T * L μ T) (b := T)).exists_isMaxOn
    (nonempty_Icc.2 hgT') (f := fun t => t * L μ t)
    (continuousOn_id.mul ((L_cont h0).mono fun x hx => hgT.le.trans hx.1))
  have hall : ∀ u, 0 < u → u ≤ T → u * L μ u ≤ t * L μ t := by
    intro u hu huT
    rcases le_total (T * L μ T) u with h1 | h1
    · exact hm ⟨h1, huT⟩
    · have h2 : T * L μ T ≤ t * L μ t := hm ⟨hgT', le_rfl⟩
      nlinarith [L_le_one h0 hu.le]
  rcases ht.2.lt_or_eq with h1 | h1
  · exact (no_max h (hgT.trans_le ht.1) h1 hall).elim
  · rw [← h1]; exact hall s hs hsT

/-- Step 2. -/
lemma cdf_low {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Id2 μ) {x : ℝ} (hx : 0 < x) :
    1 / 2 * (x / 4) * (4 / x * L μ (4 / x)) ≤ μ.real (Iic x) := by
  have h0 := nonneg_supp h
  set t := 4 / x with ht
  have htp : 0 < t := by positivity
  have h1 : L μ t ≤ μ.real (Iic x) + Real.exp (-2) * L μ (t / 2) := by
    have e : μ.real (Iic x) + Real.exp (-2) * L μ (t / 2)
        = ∫ y, ((Iic x).indicator (fun _ => (1 : ℝ)) y + Real.exp (-2) * Real.exp (-(t / 2) * y)) ∂μ := by
      rw [integral_add ((integrable_const _).indicator measurableSet_Iic)
        ((exp_int h0 (by positivity)).const_mul _), integral_const_mul,
        integral_indicator measurableSet_Iic]
      simp [L]
    rw [e]
    refine integral_mono_ae (exp_int h0 htp.le) (((integrable_const _).indicator
      measurableSet_Iic).add ((exp_int h0 (by positivity)).const_mul _)) ?_
    filter_upwards [ae_nonneg h0] with y hy
    by_cases hyx : y ≤ x
    · simp only [indicator, mem_Iic, hyx, if_true]
      have : Real.exp (-t * y) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
      have : 0 < Real.exp (-2) * Real.exp (-(t / 2) * y) := by positivity
      linarith
    · simp only [indicator, mem_Iic, hyx, if_false, zero_add]
      rw [← Real.exp_add, Real.exp_le_exp]
      have : t * x = 4 := by rw [ht]; field_simp
      push Not at hyx
      nlinarith
  have h2 := g_mono h (s := t / 2) (T := t) (by positivity) (by linarith)
  have h3 : L μ (t / 2) ≤ 2 * L μ t := by
    refine le_of_mul_le_mul_left (a := t / 2) ?_ (by positivity)
    linarith
  have h4 : Real.exp (-2) ≤ 1 / 4 := by
    have h5 := Real.add_one_le_exp (1 : ℝ)
    have h6 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)
  have h5 := L_pos h0 htp.le
  have h7 : Real.exp (-2) * L μ (t / 2) ≤ 1 / 4 * (2 * L μ t) :=
    mul_le_mul h4 h3 (L_pos h0 (by positivity)).le (by norm_num)
  have e : 1 / 2 * (x / 4) * (4 / x * L μ t) = 1 / 2 * L μ t := by field_simp
  rw [e]; linarith

/-- The distribution function of the exponential law of rate `r`. -/
noncomputable def Er (r x : ℝ) : ℝ := if 0 ≤ x then 1 - Real.exp (-(r * x)) else 0

lemma Er_pos {r x : ℝ} (hr : 0 < r) (hx : 0 < x) : 0 < Er r x := by
  rw [Er, if_pos hx.le, sub_pos, Real.exp_lt_one_iff]
  have := mul_pos hr hx
  linarith

lemma Er_of_nonpos (r : ℝ) {x : ℝ} (hx : x ≤ 0) : Er r x = 0 := by
  rw [Er]
  split_ifs with h
  · rw [le_antisymm hx h]; simp
  · rfl

lemma Er_nonneg {r : ℝ} (hr : 0 < r) (x : ℝ) : 0 ≤ Er r x := by
  rcases le_or_gt x 0 with h | h
  · rw [Er_of_nonpos r h]
  · exact (Er_pos hr h).le

lemma Er_le_one (r x : ℝ) : Er r x ≤ 1 := by
  rw [Er]; split_ifs
  · linarith [Real.exp_pos (-(r * x))]
  · norm_num

lemma Er_le_mul {r x : ℝ} (hx : 0 ≤ x) : Er r x ≤ r * x := by
  rw [Er, if_pos hx]; linarith [Real.add_one_le_exp (-(r * x))]

lemma Er_meas (r : ℝ) : Measurable (Er r) := by
  unfold Er
  exact Measurable.ite measurableSet_Ici (by fun_prop) measurable_const

lemma exp_Iic {r : ℝ} (hr : 0 < r) (x : ℝ) : (expMeasure r).real (Iic x) = Er r x := by
  have := isProbabilityMeasure_expMeasure hr
  rw [← cdf_eq_real, cdf_expMeasure_eq hr, Er]

lemma exp_ac (r : ℝ) : expMeasure r ≪ volume := withDensity_absolutelyContinuous _ _

lemma exp_Iio {r : ℝ} (hr : 0 < r) (x : ℝ) : (expMeasure r).real (Iio x) = Er r x := by
  rw [← exp_Iic hr]
  exact measureReal_congr ((exp_ac r).ae_eq Iio_ae_eq_Iic)

/-- The convolution formula behind the maximum identity. -/
lemma exp_conv {r : ℝ} (hr : 0 < r) (n : ℕ) (hn : n ≠ 0) (x : ℝ) :
    ∫ z, Er r (x - z / ((n : ℝ) + 1)) ^ n ∂(expMeasure r) = Er r x ^ (n + 1) := by
  have hm : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have e0 : ∫ z, Er r (x - z / ((n : ℝ) + 1)) ^ n ∂(expMeasure r)
      = ∫ z, exponentialPDFReal r z * Er r (x - z / ((n : ℝ) + 1)) ^ n := by
    have h1 : expMeasure r = volume.withDensity (exponentialPDF r) := rfl
    rw [h1, integral_withDensity_eq_integral_toReal_smul (by
      unfold exponentialPDF; fun_prop) (.of_forall fun x => by simp [exponentialPDF])]
    refine integral_congr_ae (.of_forall fun z => ?_)
    simp only [exponentialPDF, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (exponentialPDFReal_nonneg hr z)]
  have hpdf : ∀ z, exponentialPDFReal r z = if 0 ≤ z then r * Real.exp (-(r * z)) else 0 := by
    intro z
    rw [exponentialPDFReal, gammaPDFReal]
    simp
  rw [e0]
  rcases le_or_gt x 0 with hx | hx
  · rw [Er_of_nonpos r hx, zero_pow (by omega)]
    refine integral_eq_zero_of_ae (.of_forall fun z => ?_)
    simp only [Pi.zero_apply, hpdf]
    split_ifs with hz
    · rw [Er_of_nonpos r (by have : 0 ≤ z / ((n : ℝ) + 1) := by positivity
                             linarith), zero_pow hn, mul_zero]
    · rw [zero_mul]
  set m : ℝ := (n : ℝ) + 1 with hmdef
  have hmx : 0 ≤ m * x := by positivity
  have e1 : (fun z => exponentialPDFReal r z * Er r (x - z / m) ^ n)
      = (Icc 0 (m * x)).indicator fun z =>
        r * Real.exp (-(r * z)) * (1 - Real.exp (-(r * (x - z / m)))) ^ n := by
    ext z
    rw [hpdf, indicator]
    by_cases hz : 0 ≤ z
    · by_cases hz2 : z ≤ m * x
      · have : 0 ≤ x - z / m := by
          rw [sub_nonneg, div_le_iff₀ hm]; linarith
        rw [if_pos hz, if_pos ⟨hz, hz2⟩, Er, if_pos this]
      · have : x - z / m ≤ 0 := by
          push Not at hz2
          rw [sub_nonpos, le_div_iff₀ hm]; linarith
        rw [if_neg (fun h : z ∈ Icc 0 (m * x) => hz2 (mem_Icc.1 h).2), Er_of_nonpos r this,
          zero_pow hn, mul_zero]
    · rw [if_neg hz, if_neg (fun h : z ∈ Icc 0 (m * x) => hz (mem_Icc.1 h).1), zero_mul]
  rw [e1, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hmx]
  have hd : ∀ z ∈ uIcc 0 (m * x), HasDerivAt
      (fun z => -(Real.exp (-(r * z / m)) - Real.exp (-(r * x))) ^ (n + 1))
      (r * Real.exp (-(r * z)) * (1 - Real.exp (-(r * (x - z / m)))) ^ n) z := by
    intro z _
    have h1 : HasDerivAt (fun z : ℝ => -(r * z / m)) (-(r / m)) z := by
      have := (((hasDerivAt_id z).const_mul r).div_const m).fun_neg
      simpa using this
    have h2 := ((h1.exp.sub_const (Real.exp (-(r * x)))).pow (n + 1)).neg
    refine h2.congr_deriv ?_
    simp only [Nat.add_sub_cancel]
    have h3 : Real.exp (-(r * z / m)) - Real.exp (-(r * x))
        = Real.exp (-(r * z / m)) * (1 - Real.exp (-(r * (x - z / m)))) := by
      rw [mul_sub, ← Real.exp_add, mul_one]; congr 2; ring
    have h4 : Real.exp (-(r * z)) = Real.exp (-(r * z / m)) ^ (n + 1) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; rw [← hmdef]; field_simp
    rw [h3, h4, mul_pow, pow_succ]
    push_cast
    rw [← hmdef]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [Er, if_pos hx.le]
  have : r * (m * x) / m = r * x := by field_simp
  rw [this]
  simp

lemma exp_prod {r : ℝ} (hr : 0 < r) (x : ℝ) :
    ∫ z, Er r (x - z / 2) ∂(expMeasure r) = Er r x ^ 2 := by
  have := exp_conv hr 1 one_ne_zero x
  norm_num at this
  exact this

lemma exp_charge {r : ℝ} (hr : 0 < r) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {p : ℝ → Prop}
    (h : ∀ᵐ z ∂(expMeasure r), p z) : ∃ z, a < z ∧ z < b ∧ p z := by
  have := isProbabilityMeasure_expMeasure hr
  by_contra hcon
  push Not at hcon
  have h1 : expMeasure r (Ioo a b) = 0 := by
    refine measure_mono_null (fun z hz => ?_) (ae_iff.1 h)
    exact hcon z hz.1 hz.2
  have h2 : (expMeasure r).real (Iio b) ≤ (expMeasure r).real (Iic a) := by
    rw [← Iic_union_Ioo_eq_Iio hab]
    refine (measureReal_union_le _ _).trans ?_
    simp [Measure.real, h1]
  rw [exp_Iio hr, exp_Iic hr, Er, Er, if_pos ha, if_pos (ha.trans hab.le)] at h2
  have h3 : Real.exp (-(r * b)) < Real.exp (-(r * a)) := by
    rw [Real.exp_lt_exp]; nlinarith
  linarith

lemma bdd_int {ν : Measure ℝ} [IsProbabilityMeasure ν] {f : ℝ → ℝ} (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (h1 : ∀ x, f x ≤ 1) : Integrable f ν :=
  Integrable.of_bound (C := 1) hf.aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 x)]; exact h1 x)

/-- Step 3 (a). -/
lemma comp_low {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Id2 μ) {r k x₀ : ℝ} (hr : 0 < r)
    (hk : 0 < k) (hx₀ : 0 < x₀) (hall : ∀ y, 0 < y → k * Er r y ≤ μ.real (Iio y))
    (heq : μ.real (Iio x₀) = k * Er r x₀) {d : ℝ} (hd : 0 < d) :
    ∃ y, 0 < y ∧ y < d ∧ μ.real (Iio y) = k * Er r y := by
  have := isProbabilityMeasure_expMeasure hr
  have hall' : ∀ y, k * Er r y ≤ μ.real (Iio y) := by
    intro y
    rcases le_or_gt y 0 with hy | hy
    · rw [Er_of_nonpos r hy, mul_zero]; exact measureReal_nonneg
    · exact hall y hy
  have iE : ∀ {f : ℝ → ℝ} (_ : Measurable f) (ν : Measure ℝ) [IsProbabilityMeasure ν],
      Integrable (fun u => Er r (f u)) ν := fun hf ν _ =>
    bdd_int ((Er_meas r).comp hf) (fun _ => Er_nonneg hr _) (fun _ => Er_le_one _ _)
  have iF : ∀ {f : ℝ → ℝ} (_ : Measurable f) (ν : Measure ℝ) [IsProbabilityMeasure ν],
      Integrable (fun u => μ.real (Iio (f u))) ν := fun hf ν _ =>
    bdd_int ((cdfl_meas μ).comp hf) (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one)
  have hA := sq_lt h x₀
  rw [prod_lt μ μ 2 x₀ two_pos] at hA
  have hAB : k * ∫ u, Er r (2 * (x₀ - u)) ∂μ ≤ ∫ u, μ.real (Iio (2 * (x₀ - u))) ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono ((iE (by fun_prop) μ).const_mul k) (iF (by fun_prop) μ) fun u => hall' _
  have hB : ∫ u, Er r (2 * (x₀ - u)) ∂μ = ∫ z, μ.real (Iio (x₀ - z / 2)) ∂(expMeasure r) := by
    rw [← prod_lt' μ (expMeasure r) 2 x₀, prod_lt μ (expMeasure r) 2 x₀ two_pos]
    simp only [exp_Iio hr]
  have hBC : ∫ z, μ.real (Iio (x₀ - z / 2)) ∂(expMeasure r) ≤ k * Er r x₀ ^ 2 := by
    rw [← hB]
    refine le_of_mul_le_mul_left (a := k) (hAB.trans ?_) hk
    rw [← hA, heq]; apply le_of_eq; ring
  have hint : Integrable (fun z => μ.real (Iio (x₀ - z / 2)) - k * Er r (x₀ - z / 2))
      (expMeasure r) := (iF (by fun_prop) _).sub ((iE (by fun_prop) _).const_mul k)
  have hnn : ∀ z, 0 ≤ μ.real (Iio (x₀ - z / 2)) - k * Er r (x₀ - z / 2) :=
    fun z => sub_nonneg.2 (hall' _)
  have hz : ∫ z, (μ.real (Iio (x₀ - z / 2)) - k * Er r (x₀ - z / 2)) ∂(expMeasure r) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hnn)
    rw [integral_sub (iF (by fun_prop) _) ((iE (by fun_prop) _).const_mul k), integral_const_mul,
      exp_prod hr]
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg hnn hint).1 hz
  have hmin : 0 < min d x₀ := lt_min hd hx₀
  obtain ⟨z, hz1, hz2, hz3⟩ := exp_charge hr (a := 2 * (x₀ - min d x₀)) (b := 2 * x₀)
    (by have := min_le_right d x₀; linarith) (by linarith) hae
  refine ⟨x₀ - z / 2, by linarith, ?_, ?_⟩
  · have := min_le_left d x₀; linarith
  · simp only [Pi.zero_apply] at hz3; linarith

/-- Step 3 (b). -/
lemma comp_high {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Id2 μ) {r k x₀ : ℝ} (hr : 0 < r)
    (hk : 0 < k) (hx₀ : 0 < x₀) (hzero : μ.real (Iic 0) = 0)
    (hall : ∀ y, 0 < y → μ.real (Iic y) ≤ k * Er r y)
    (heq : μ.real (Iic x₀) = k * Er r x₀) {d : ℝ} (hd : 0 < d) :
    ∃ y, 0 < y ∧ y < d ∧ μ.real (Iic y) = k * Er r y := by
  have := isProbabilityMeasure_expMeasure hr
  have hall' : ∀ y, μ.real (Iic y) ≤ k * Er r y := by
    intro y
    rcases le_or_gt y 0 with hy | hy
    · rw [Er_of_nonpos r hy, mul_zero, ← hzero]
      exact measureReal_mono (Iic_subset_Iic.2 hy)
    · exact hall y hy
  have iE : ∀ {f : ℝ → ℝ} (_ : Measurable f) (ν : Measure ℝ) [IsProbabilityMeasure ν],
      Integrable (fun u => Er r (f u)) ν := fun hf ν _ =>
    bdd_int ((Er_meas r).comp hf) (fun _ => Er_nonneg hr _) (fun _ => Er_le_one _ _)
  have iF : ∀ {f : ℝ → ℝ} (_ : Measurable f) (ν : Measure ℝ) [IsProbabilityMeasure ν],
      Integrable (fun u => μ.real (Iic (f u))) ν := fun hf ν _ =>
    bdd_int ((cdf_meas μ).comp hf) (fun _ => measureReal_nonneg) (fun _ => measureReal_le_one)
  have hA := sq_le h x₀
  rw [prod_le μ μ 2 x₀ two_pos] at hA
  have hAB : ∫ u, μ.real (Iic (2 * (x₀ - u))) ∂μ ≤ k * ∫ u, Er r (2 * (x₀ - u)) ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono (iF (by fun_prop) μ) ((iE (by fun_prop) μ).const_mul k) fun u => hall' _
  have hB : ∫ u, Er r (2 * (x₀ - u)) ∂μ = ∫ z, μ.real (Iic (x₀ - z / 2)) ∂(expMeasure r) := by
    rw [← prod_le' μ (expMeasure r) 2 x₀, prod_le μ (expMeasure r) 2 x₀ two_pos]
    simp only [exp_Iic hr]
  have hBC : k * Er r x₀ ^ 2 ≤ ∫ z, μ.real (Iic (x₀ - z / 2)) ∂(expMeasure r) := by
    rw [← hB]
    refine le_of_mul_le_mul_left (a := k) (le_trans ?_ hAB) hk
    rw [← hA, heq]; apply le_of_eq; ring
  have hint : Integrable (fun z => k * Er r (x₀ - z / 2) - μ.real (Iic (x₀ - z / 2)))
      (expMeasure r) := ((iE (by fun_prop) _).const_mul k).sub (iF (by fun_prop) _)
  have hnn : ∀ z, 0 ≤ k * Er r (x₀ - z / 2) - μ.real (Iic (x₀ - z / 2)) :=
    fun z => sub_nonneg.2 (hall' _)
  have hz : ∫ z, (k * Er r (x₀ - z / 2) - μ.real (Iic (x₀ - z / 2))) ∂(expMeasure r) = 0 := by
    refine le_antisymm ?_ (integral_nonneg hnn)
    rw [integral_sub ((iE (by fun_prop) _).const_mul k) (iF (by fun_prop) _), integral_const_mul,
      exp_prod hr]
    linarith
  have hae := (integral_eq_zero_iff_of_nonneg hnn hint).1 hz
  have hmin : 0 < min d x₀ := lt_min hd hx₀
  obtain ⟨z, hz1, hz2, hz3⟩ := exp_charge hr (a := 2 * (x₀ - min d x₀)) (b := 2 * x₀)
    (by have := min_le_right d x₀; linarith) (by linarith) hae
  refine ⟨x₀ - z / 2, by linarith, ?_, ?_⟩
  · have := min_le_left d x₀; linarith
  · simp only [Pi.zero_apply] at hz3; linarith

lemma Er_cont {r x : ℝ} (hx : 0 < x) : ContinuousAt (Er r) x := by
  have : (fun x => 1 - Real.exp (-(r * x))) =ᶠ[𝓝 x] Er r := by
    filter_upwards [lt_mem_nhds hx] with y hy
    rw [Er, if_pos hy.le]
  exact ContinuousAt.congr (by fun_prop) this

lemma Er_top {r : ℝ} (hr : 0 < r) : Tendsto (Er r) atTop (𝓝 1) := by
  have := isProbabilityMeasure_expMeasure hr
  have h := tendsto_cdf_atTop (expMeasure r)
  exact h.congr fun x => by rw [cdf_eq_real, exp_Iic hr]

lemma cdfl_lsc {μ : Measure ℝ} [IsProbabilityMeasure μ] {x c : ℝ} (hc : c < μ.real (Iio x)) :
    ∀ᶠ y in 𝓝 x, c < μ.real (Iio y) := by
  obtain ⟨u, hu1, hu2, hu3⟩ := exists_seq_strictMono_tendsto x
  have h1 : Tendsto (fun n => μ (Iio (u n))) atTop (𝓝 (μ (⋃ n, Iio (u n)))) :=
    tendsto_measure_iUnion_atTop fun a b hab => Iio_subset_Iio (hu1.monotone hab)
  have h2 : (⋃ n, Iio (u n)) = Iio x := by
    ext y
    simp only [mem_iUnion, mem_Iio]
    constructor
    · rintro ⟨n, hn⟩; exact hn.trans (hu2 n)
    · intro hy
      exact (hu3.eventually (lt_mem_nhds hy)).exists
  rw [h2] at h1
  have h3 := (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h1
  obtain ⟨n, hn⟩ := (h3.eventually (lt_mem_nhds hc)).exists
  filter_upwards [lt_mem_nhds (hu2 n)] with y hy
  exact lt_of_lt_of_le hn (measureReal_mono (Iio_subset_Iio hy.le))

lemma cdf_usc {μ : Measure ℝ} [IsProbabilityMeasure μ] {x c : ℝ} (hc : μ.real (Iic x) < c) :
    ∀ᶠ y in 𝓝 x, μ.real (Iic y) < c := by
  have h1 := (cdf μ).right_continuous x
  have h2 : ∀ᶠ y in 𝓝[≥] x, cdf μ y < c :=
    h1.eventually (gt_mem_nhds (by rwa [cdf_eq_real]))
  rw [eventually_nhdsWithin_iff] at h2
  filter_upwards [h2] with y hy
  rcases le_total x y with h | h
  · rw [← cdf_eq_real]; exact hy h
  · exact (measureReal_mono (Iic_subset_Iic.2 h)).trans_lt hc

/-- The minimum argument for `F(x-)/E(x)`. -/
lemma min_arg {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Id2 μ) {r x₁ : ℝ} (hr : 0 < r)
    (hpos : ∀ x, 0 < x → 0 < μ.real (Iio x)) (hx₁ : 0 < x₁)
    (hlt : μ.real (Iio x₁) < Er r x₁)
    (hnear : ∀ c, c < 1 → ∀ᶠ y in 𝓝[>] (0 : ℝ), c * Er r y < μ.real (Iio y)) : False := by
  set c := μ.real (Iio x₁) / Er r x₁ with hc
  have hEx := Er_pos hr hx₁
  have hc1 : c < 1 := (div_lt_one hEx).2 hlt
  have hc0 : 0 < c := div_pos (hpos _ hx₁) hEx
  obtain ⟨a, ha, hna⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hnear c hc1)
  have ha0 : 0 < a := ha
  have htop : Tendsto (fun x => μ.real (Iio x)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun x => μ.real (Iic (x - 1))) atTop (𝓝 1) := by
      have := (tendsto_cdf_atTop μ).comp (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)
      refine this.congr fun x => ?_
      simp [cdf_eq_real, sub_eq_add_neg]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun x => ?_)
      fun x => measureReal_le_one
    exact measureReal_mono (fun y hy => by simp only [mem_Iic, mem_Iio] at *; linarith)
  obtain ⟨b, hb⟩ := eventually_atTop.1 (htop.eventually (lt_mem_nhds hc1))
  set K := Icc (min (a / 2) x₁) (max b x₁) with hK
  have hKpos : ∀ x ∈ K, 0 < x := fun x hx => (lt_min (by positivity) hx₁).trans_le hx.1
  have hx₁K : x₁ ∈ K := ⟨min_le_right _ _, le_max_right _ _⟩
  have hlsc : LowerSemicontinuousOn (fun x => μ.real (Iio x) / Er r x) K := by
    intro x hx y hy
    apply mem_nhdsWithin_of_mem_nhds
    have hx0 := hKpos x hx
    have hE := Er_pos hr hx0
    change y < μ.real (Iio x) / Er r x at hy
    rw [lt_div_iff₀ hE] at hy
    obtain ⟨m, hm1, hm2⟩ := exists_between hy
    have h1 : ∀ᶠ z in 𝓝 x, y * Er r z < m :=
      ((continuousAt_const.mul (Er_cont hx0)).tendsto).eventually (gt_mem_nhds hm1)
    filter_upwards [h1, cdfl_lsc hm2, lt_mem_nhds hx0] with z h1 h2 h3
    change y < μ.real (Iio z) / Er r z
    rw [lt_div_iff₀ (Er_pos hr h3)]
    linarith
  obtain ⟨x₀, hx₀K, hmin⟩ := hlsc.exists_isMinOn ⟨x₁, hx₁K⟩ isCompact_Icc
  have hx₀ := hKpos _ hx₀K
  set k := μ.real (Iio x₀) / Er r x₀ with hk
  have hk0 : 0 < k := div_pos (hpos _ hx₀) (Er_pos hr hx₀)
  have hkc : k ≤ c := hmin hx₁K
  have hsmall : ∀ y, 0 < y → y < a → k * Er r y < μ.real (Iio y) := fun y hy hya =>
    (mul_le_mul_of_nonneg_right hkc (Er_nonneg hr y)).trans_lt (hna ⟨hy, hya⟩)
  have hall : ∀ y, 0 < y → k * Er r y ≤ μ.real (Iio y) := by
    intro y hy
    by_cases hyK : y ∈ K
    · have : k ≤ μ.real (Iio y) / Er r y := hmin hyK
      rwa [le_div_iff₀ (Er_pos hr hy)] at this
    · rcases lt_or_ge y a with hya | hya
      · exact (hsmall y hy hya).le
      · have h1 : b ≤ y := by
          by_contra hcon
          push Not at hcon
          exact hyK ⟨(min_le_left _ _).trans (by linarith), hcon.le.trans (le_max_left _ _)⟩
        have h2 := hb y h1
        nlinarith [Er_le_one r y, Er_nonneg hr y]
  obtain ⟨y, hy1, hy2, hy3⟩ := comp_low h hr hk0 hx₀ hall
    (by rw [hk]; field_simp [(Er_pos hr hx₀).ne']) ha0
  exact absurd hy3 (hsmall y hy1 hy2).ne'

/-- The maximum argument for `F(x)/E(x)`. -/
lemma max_arg {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Id2 μ) {r x₁ : ℝ} (hr : 0 < r)
    (hzero : μ.real (Iic 0) = 0) (hx₁ : 0 < x₁)
    (hlt : Er r x₁ < μ.real (Iic x₁))
    (hnear : ∀ c, 1 < c → ∀ᶠ y in 𝓝[>] (0 : ℝ), μ.real (Iic y) < c * Er r y) : False := by
  set c := μ.real (Iic x₁) / Er r x₁ with hc
  have hEx := Er_pos hr hx₁
  have hc1 : 1 < c := (one_lt_div hEx).2 hlt
  have hc0 : 0 < c := by linarith
  obtain ⟨a, ha, hna⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (hnear c hc1)
  have ha0 : 0 < a := ha
  have htop : Tendsto (fun x => c * Er r x) atTop (𝓝 (c * 1)) := (Er_top hr).const_mul c
  obtain ⟨b, hb⟩ := eventually_atTop.1 (htop.eventually (lt_mem_nhds (show 1 < c * 1 by linarith)))
  set K := Icc (min (a / 2) x₁) (max b x₁) with hK
  have hKpos : ∀ x ∈ K, 0 < x := fun x hx => (lt_min (by positivity) hx₁).trans_le hx.1
  have hx₁K : x₁ ∈ K := ⟨min_le_right _ _, le_max_right _ _⟩
  have hlsc : UpperSemicontinuousOn (fun x => μ.real (Iic x) / Er r x) K := by
    intro x hx y hy
    apply mem_nhdsWithin_of_mem_nhds
    have hx0 := hKpos x hx
    have hE := Er_pos hr hx0
    change μ.real (Iic x) / Er r x < y at hy
    rw [div_lt_iff₀ hE] at hy
    obtain ⟨m, hm1, hm2⟩ := exists_between hy
    have h1 : ∀ᶠ z in 𝓝 x, m < y * Er r z :=
      ((continuousAt_const.mul (Er_cont hx0)).tendsto).eventually (lt_mem_nhds hm2)
    filter_upwards [h1, cdf_usc hm1, lt_mem_nhds hx0] with z h1 h2 h3
    change μ.real (Iic z) / Er r z < y
    rw [div_lt_iff₀ (Er_pos hr h3)]
    linarith
  obtain ⟨x₀, hx₀K, hmax⟩ := hlsc.exists_isMaxOn ⟨x₁, hx₁K⟩ isCompact_Icc
  have hx₀ := hKpos _ hx₀K
  set k := μ.real (Iic x₀) / Er r x₀ with hk
  have hkc : c ≤ k := hmax hx₁K
  have hk0 : 0 < k := by linarith
  have hsmall : ∀ y, 0 < y → y < a → μ.real (Iic y) < k * Er r y := fun y hy hya =>
    lt_of_lt_of_le (hna ⟨hy, hya⟩) (mul_le_mul_of_nonneg_right hkc (Er_nonneg hr y))
  have hall : ∀ y, 0 < y → μ.real (Iic y) ≤ k * Er r y := by
    intro y hy
    by_cases hyK : y ∈ K
    · have : μ.real (Iic y) / Er r y ≤ k := hmax hyK
      rwa [div_le_iff₀ (Er_pos hr hy)] at this
    · rcases lt_or_ge y a with hya | hya
      · exact (hsmall y hy hya).le
      · have h1 : b ≤ y := by
          by_contra hcon
          push Not at hcon
          exact hyK ⟨(min_le_left _ _).trans (by linarith), hcon.le.trans (le_max_left _ _)⟩
        have h2 := hb y h1
        have h3 : μ.real (Iic y) ≤ 1 := measureReal_le_one
        nlinarith [Er_nonneg hr y]
  obtain ⟨y, hy1, hy2, hy3⟩ := comp_high h hr hk0 hx₀ hzero hall
    (by rw [hk]; field_simp [(Er_pos hr hx₀).ne']) ha0
  exact absurd hy3 (hsmall y hy1 hy2).ne

/-- The weighted average in the Tauberian step. -/
noncomputable def Av (μ : Measure ℝ) (φ : ℝ → ℝ) (t : ℝ) : ℝ :=
  t * ∫ y, Real.exp (-t * y) * φ (Real.exp (-t * y)) ∂μ

lemma exp_mem {t y : ℝ} (ht : 0 ≤ t) (hy : 0 ≤ y) : Real.exp (-t * y) ∈ Icc (0 : ℝ) 1 :=
  ⟨(Real.exp_pos _).le, by rw [Real.exp_le_one_iff]; nlinarith⟩

lemma Av_int {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Iio 0) = 0) {φ : ℝ → ℝ}
    (hφ : Continuous φ) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun y => Real.exp (-t * y) * φ (Real.exp (-t * y))) μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hφ.continuousOn
  refine Integrable.of_bound (C := C) (by fun_prop) ?_
  filter_upwards [ae_nonneg h0] with y hy
  have h1 := exp_mem ht hy
  have h2 := hC _ h1
  rw [norm_mul, Real.norm_of_nonneg h1.1]
  nlinarith [norm_nonneg (φ (Real.exp (-t * y))), h1.1, h1.2]

lemma Av_poly {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Iio 0) = 0) {Q : ℝ}
    (hQ : Tendsto (fun t => t * L μ t) atTop (𝓝 Q)) (p : Polynomial ℝ) :
    Tendsto (Av μ fun z => p.eval z) atTop (𝓝 (Q * ∫ z in (0 : ℝ)..1, p.eval z)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have e : Q * ∫ z in (0 : ℝ)..1, (p + q).eval z
        = Q * (∫ z in (0 : ℝ)..1, p.eval z) + Q * ∫ z in (0 : ℝ)..1, q.eval z := by
      simp only [Polynomial.eval_add]
      rw [intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
        (q.continuous.intervalIntegrable _ _)]
      ring
    rw [e]
    refine (hp.add hq).congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    simp only [Av, Polynomial.eval_add, mul_add]
    rw [integral_add (Av_int h0 p.continuous ht) (Av_int h0 q.continuous ht), mul_add]
  | monomial k a =>
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have h1 : Tendsto (fun t : ℝ => ((k : ℝ) + 1) * t) atTop atTop :=
      tendsto_id.const_mul_atTop hk
    have h2 := (hQ.comp h1).const_mul (a / ((k : ℝ) + 1))
    have e : Q * ∫ z in (0 : ℝ)..1, (Polynomial.monomial k a).eval z = a / ((k : ℝ) + 1) * Q := by
      simp only [Polynomial.eval_monomial]
      rw [intervalIntegral.integral_const_mul, integral_pow]
      simp; ring
    rw [e]
    refine h2.congr fun t => ?_
    simp only [Function.comp, Av, Polynomial.eval_monomial, L]
    have e2 : ∀ y, Real.exp (-t * y) * (a * Real.exp (-t * y) ^ k)
        = a * Real.exp (-(((k : ℝ) + 1) * t) * y) := by
      intro y
      rw [← Real.exp_nat_mul, mul_left_comm, ← Real.exp_add]; congr 2; ring
    simp only [e2, integral_const_mul]
    field_simp

lemma Av_cont {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Iio 0) = 0) {Q : ℝ}
    (hQ0 : 0 ≤ Q) (hQ : Tendsto (fun t => t * L μ t) atTop (𝓝 Q))
    (hle : ∀ t, 0 < t → t * L μ t ≤ Q) {φ : ℝ → ℝ} (hφ : Continuous φ) :
    Tendsto (Av μ φ) atTop (𝓝 (Q * ∫ z in (0 : ℝ)..1, φ z)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ := ε / (4 * (Q + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 φ hφ.continuousOn δ hδ0
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (Av_poly h0 hQ p) (ε / 2) (by positivity)
  refine ⟨max N 1, fun t ht => ?_⟩
  have ht0 : 0 < t := lt_of_lt_of_le one_pos ((le_max_right _ _).trans ht)
  have h1 := hN t ((le_max_left _ _).trans ht)
  rw [Real.dist_eq] at h1 ⊢
  have h2 : |Av μ φ t - Av μ (fun z => p.eval z) t| ≤ δ * Q := by
    rw [Av, Av, ← mul_sub, ← integral_sub (Av_int h0 hφ ht0.le) (Av_int h0 p.continuous ht0.le),
      abs_mul, abs_of_pos ht0]
    have h3 : |∫ y, (Real.exp (-t * y) * φ (Real.exp (-t * y))
        - Real.exp (-t * y) * p.eval (Real.exp (-t * y))) ∂μ| ≤ ∫ y, δ * Real.exp (-t * y) ∂μ := by
      rw [← Real.norm_eq_abs]
      refine norm_integral_le_of_norm_le ((exp_int h0 ht0.le).const_mul δ) ?_
      filter_upwards [ae_nonneg h0] with y hy
      have h4 := exp_mem ht0.le hy
      have h5 := hp _ h4
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg h4.1, Real.norm_eq_abs, abs_sub_comm, mul_comm]
      exact mul_le_mul_of_nonneg_right h5.le h4.1
    rw [integral_const_mul] at h3
    calc _ ≤ t * (δ * L μ t) := mul_le_mul_of_nonneg_left h3 ht0.le
      _ = δ * (t * L μ t) := by ring
      _ ≤ δ * Q := mul_le_mul_of_nonneg_left (hle t ht0) hδ0.le
  have h6 : |(∫ z in (0 : ℝ)..1, p.eval z) - ∫ z in (0 : ℝ)..1, φ z| ≤ δ := by
    rw [← intervalIntegral.integral_sub (p.continuous.intervalIntegrable _ _)
      (hφ.intervalIntegrable _ _), ← Real.norm_eq_abs]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1) (C := δ)
      (f := fun z => p.eval z - φ z) (fun z hz => by
        rw [uIoc_of_le zero_le_one] at hz
        rw [Real.norm_eq_abs]; exact (hp z ⟨hz.1.le, hz.2⟩).le)
    simpa using this
  have h7 : |Q * (∫ z in (0 : ℝ)..1, p.eval z) - Q * ∫ z in (0 : ℝ)..1, φ z| ≤ δ * Q := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hQ0, mul_comm]
    exact mul_le_mul_of_nonneg_right h6 hQ0
  have h8 : δ * Q ≤ ε / 4 := by
    rw [hδ, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have h9 := abs_lt.1 h1
  have h10 := abs_le.1 h2
  have h11 := abs_le.1 h7
  rw [abs_lt]
  constructor <;> linarith

/-- A continuous cut-off between `[0,1]` and `[0,1+η]`. -/
noncomputable def cut (η s : ℝ) : ℝ := max 0 (min 1 ((1 + η - s) / η))

/-- The cut-off in the variable `z = exp (-s)`, divided by `z`. -/
noncomputable def ph (η z : ℝ) : ℝ :=
  cut η (-Real.log (max z (Real.exp (-(1 + η))))) / max z (Real.exp (-(1 + η)))

lemma ph_cont (η : ℝ) : Continuous (ph η) := by
  have h : ∀ z : ℝ, max z (Real.exp (-(1 + η))) ≠ 0 := fun z =>
    ((Real.exp_pos _).trans_le (le_max_right _ _)).ne'
  have h1 : Continuous (cut η) := by unfold cut; fun_prop
  have h2 : Continuous fun z : ℝ => max z (Real.exp (-(1 + η))) := by fun_prop
  exact (h1.comp (h2.log h).neg).div h2 h

lemma cut_nonneg (η s : ℝ) : 0 ≤ cut η s := le_max_left _ _

lemma cut_le (η s : ℝ) : cut η s ≤ 1 := max_le zero_le_one (min_le_left _ _)

lemma cut_one {η s : ℝ} (hη : 0 < η) (hs : s ≤ 1) : cut η s = 1 := by
  have : 1 ≤ (1 + η - s) / η := by rw [le_div_iff₀ hη]; linarith
  rw [cut, min_eq_left this, max_eq_right zero_le_one]

lemma cut_zero {η s : ℝ} (hη : 0 < η) (hs : 1 + η ≤ s) : cut η s = 0 := by
  have : (1 + η - s) / η ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hη.le
  rw [cut, max_eq_left ((min_le_right _ _).trans this)]

lemma ph_nonneg (η z : ℝ) : 0 ≤ ph η z :=
  div_nonneg (cut_nonneg _ _) ((Real.exp_pos _).le.trans (le_max_right _ _))

lemma ph_small {η z : ℝ} (hη : 0 < η) (hz : z ≤ Real.exp (-(1 + η))) : ph η z = 0 := by
  rw [ph, max_eq_right hz, Real.log_exp, neg_neg, cut_zero hη le_rfl, zero_div]

lemma ph_large {η z : ℝ} (hz : Real.exp (-(1 + η)) ≤ z) : ph η z = cut η (-Real.log z) / z := by
  rw [ph, max_eq_left hz]

lemma ph_low {η s : ℝ} (hη : 0 < η) (hs : s ≤ 1) :
    Real.exp (-s) * ph η (Real.exp (-s)) = 1 := by
  rw [ph_large (Real.exp_le_exp.2 (by linarith)), Real.log_exp, neg_neg, cut_one hη hs]
  field_simp

lemma ph_le (η s : ℝ) : Real.exp (-s) * ph η (Real.exp (-s)) ≤ 1 := by
  rw [ph, mul_div_assoc', div_le_one ((Real.exp_pos _).trans_le (le_max_right _ _))]
  calc _ ≤ Real.exp (-s) * 1 := mul_le_mul_of_nonneg_left (cut_le _ _) (Real.exp_pos _).le
    _ ≤ _ := by rw [mul_one]; exact le_max_left _ _

lemma ph_integral {η : ℝ} (hη : 0 < η) :
    1 ≤ ∫ z in (0 : ℝ)..1, ph η z ∧ ∫ z in (0 : ℝ)..1, ph η z ≤ 1 + η := by
  have hI : ∀ a b, IntervalIntegrable (ph η) volume a b := fun a b =>
    (ph_cont η).intervalIntegrable a b
  have hinv : ∀ s : ℝ, 0 ≤ s → ∫ z in Real.exp (-s)..1, z⁻¹ = s := by
    intro s hs
    rw [integral_inv_of_pos (Real.exp_pos _) one_pos, one_div, ← Real.exp_neg, neg_neg,
      Real.log_exp]
  have hii : ∀ s : ℝ, 0 ≤ s → IntervalIntegrable (fun z : ℝ => z⁻¹) volume (Real.exp (-s)) 1 := by
    intro s hs
    refine intervalIntegral.intervalIntegrable_inv (fun z hz => ?_) continuousOn_id
    rw [uIcc_of_le (Real.exp_le_one_iff.2 (by linarith))] at hz
    exact ((Real.exp_pos _).trans_le hz.1).ne'
  constructor
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 (Real.exp (-1))) (hI _ 1)]
    have h1 : 0 ≤ ∫ z in (0 : ℝ)..Real.exp (-1), ph η z :=
      intervalIntegral.integral_nonneg (Real.exp_pos _).le fun z _ => ph_nonneg η z
    have h2 : ∫ z in Real.exp (-1)..1, z⁻¹ ≤ ∫ z in Real.exp (-1)..1, ph η z := by
      refine intervalIntegral.integral_mono_on (Real.exp_le_one_iff.2 (by norm_num))
        (hii 1 zero_le_one) (hI _ _) fun z hz => ?_
      have hz0 : 0 < z := (Real.exp_pos _).trans_le hz.1
      have h3 := ph_low (s := -Real.log z) hη (by
        have := Real.log_le_log (Real.exp_pos _) hz.1
        rw [Real.log_exp] at this; linarith)
      rw [neg_neg, Real.exp_log hz0] at h3
      rw [inv_eq_one_div, div_le_iff₀ hz0]; linarith
    rw [hinv 1 zero_le_one] at h2
    linarith
  · rw [← intervalIntegral.integral_add_adjacent_intervals (hI 0 (Real.exp (-(1 + η)))) (hI _ 1)]
    have h1 : ∫ z in (0 : ℝ)..Real.exp (-(1 + η)), ph η z = 0 := by
      refine intervalIntegral.integral_zero_ae (.of_forall fun z hz => ?_)
      rw [uIoc_of_le (Real.exp_pos _).le] at hz
      exact ph_small hη hz.2
    have h2 : ∫ z in Real.exp (-(1 + η))..1, ph η z ≤ ∫ z in Real.exp (-(1 + η))..1, z⁻¹ := by
      refine intervalIntegral.integral_mono_on (Real.exp_le_one_iff.2 (by linarith))
        (hI _ _) (hii _ (by linarith)) fun z hz => ?_
      have hz0 : 0 < z := (Real.exp_pos _).trans_le hz.1
      have h3 := ph_le η (-Real.log z)
      rw [neg_neg, Real.exp_log hz0] at h3
      rw [inv_eq_one_div, le_div_iff₀ hz0]; linarith
    rw [hinv _ (by linarith)] at h2
    linarith

lemma Av_ge {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Iio 0) = 0) {η t : ℝ} (hη : 0 < η)
    (ht : 0 < t) : t * μ.real (Iic (1 / t)) ≤ Av μ (ph η) t := by
  refine mul_le_mul_of_nonneg_left ?_ ht.le
  have e : μ.real (Iic (1 / t)) = ∫ y, (Iic (1 / t)).indicator (fun _ => (1 : ℝ)) y ∂μ := by
    rw [integral_indicator measurableSet_Iic]; simp
  rw [e]
  refine integral_mono ((integrable_const _).indicator measurableSet_Iic)
    (Av_int h0 (ph_cont η) ht.le) fun y => ?_
  by_cases hy : y ≤ 1 / t
  · simp only [indicator, mem_Iic, hy, if_true]
    rw [le_div_iff₀ ht] at hy
    have := ph_low (s := t * y) hη (by linarith)
    rw [neg_mul]; exact this.ge
  · simp only [indicator, mem_Iic, hy, if_false]
    exact mul_nonneg (Real.exp_pos _).le (ph_nonneg _ _)

lemma Av_le {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Iio 0) = 0) {η t : ℝ} (hη : 0 < η)
    (ht : 0 < t) : Av μ (ph η) t ≤ t * μ.real (Iic ((1 + η) / t)) := by
  refine mul_le_mul_of_nonneg_left ?_ ht.le
  have e : μ.real (Iic ((1 + η) / t))
      = ∫ y, (Iic ((1 + η) / t)).indicator (fun _ => (1 : ℝ)) y ∂μ := by
    rw [integral_indicator measurableSet_Iic]; simp
  rw [e]
  refine integral_mono (Av_int h0 (ph_cont η) ht.le)
    ((integrable_const _).indicator measurableSet_Iic) fun y => ?_
  by_cases hy : y ≤ (1 + η) / t
  · simp only [indicator, mem_Iic, hy, if_true]
    rw [neg_mul]; exact ph_le η (t * y)
  · simp only [indicator, mem_Iic, hy, if_false]
    push Not at hy
    rw [div_lt_iff₀ ht] at hy
    rw [ph_small hη (Real.exp_le_exp.2 (by linarith)), mul_zero]

lemma small_eta {a b : ℝ} (h : a < b) : ∃ η : ℝ, 0 < η ∧ a * (1 + η) < b := by
  have h1 : Tendsto (fun η : ℝ => a * (1 + η)) (𝓝[>] 0) (𝓝 (a * (1 + 0))) :=
    (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
  obtain ⟨η, h2, h3⟩ := ((h1.eventually (gt_mem_nhds (by simpa using h))).and
    self_mem_nhdsWithin).exists
  exact ⟨η, h3, h2⟩

/-- Karamata, upper half. -/
lemma kar_up {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Iio 0) = 0) {Q q : ℝ}
    (hQ0 : 0 < Q) (hQ : Tendsto (fun t => t * L μ t) atTop (𝓝 Q))
    (hle : ∀ t, 0 < t → t * L μ t ≤ Q) (hq : Q < q) :
    ∀ᶠ y in 𝓝[>] (0 : ℝ), μ.real (Iic y) < q * y := by
  obtain ⟨η, hη, hη2⟩ := small_eta hq
  have h1 := Av_cont h0 hQ0.le hQ hle (ph_cont η)
  have h2 : Q * ∫ z in (0 : ℝ)..1, ph η z < q :=
    (mul_le_mul_of_nonneg_left (ph_integral hη).2 hQ0.le).trans_lt hη2
  have h3 := tendsto_inv_nhdsGT_zero.eventually (h1.eventually (gt_mem_nhds h2))
  filter_upwards [h3, self_mem_nhdsWithin] with y hy hy0
  have hy0 : 0 < y := hy0
  have h4 := (Av_ge h0 hη (inv_pos.2 hy0)).trans_lt hy
  rw [one_div, inv_inv, inv_mul_lt_iff₀ hy0] at h4
  linarith

/-- Karamata, lower half. -/
lemma kar_low {μ : Measure ℝ} [IsProbabilityMeasure μ] (h0 : μ (Iio 0) = 0) {Q q : ℝ}
    (hQ0 : 0 < Q) (hQ : Tendsto (fun t => t * L μ t) atTop (𝓝 Q))
    (hle : ∀ t, 0 < t → t * L μ t ≤ Q) (hq : q < Q) :
    ∀ᶠ y in 𝓝[>] (0 : ℝ), q * y < μ.real (Iic y) := by
  obtain ⟨η, hη, hη2⟩ := small_eta hq
  have h1 := Av_cont h0 hQ0.le hQ hle (ph_cont η)
  have h2 : q * (1 + η) < Q * ∫ z in (0 : ℝ)..1, ph η z :=
    hη2.trans_le (le_mul_of_one_le_right hQ0.le (ph_integral hη).1)
  have hη1 : 0 < 1 + η := by linarith
  have h3 := (tendsto_inv_nhdsGT_zero.const_mul_atTop hη1).eventually
    (h1.eventually (lt_mem_nhds h2))
  filter_upwards [h3, self_mem_nhdsWithin] with y hy hy0
  have hy0 : 0 < y := hy0
  have h4 := hy.trans_le (Av_le h0 hη (mul_pos hη1 (inv_pos.2 hy0)))
  have e : (1 + η) / ((1 + η) * y⁻¹) = y := by field_simp
  rw [e] at h4
  have h5 : q * (1 + η) * y < (1 + η) * y⁻¹ * μ.real (Iic y) * y := mul_lt_mul_of_pos_right h4 hy0
  have h6 : (1 + η) * y⁻¹ * μ.real (Iic y) * y = (1 + η) * μ.real (Iic y) := by field_simp
  rw [h6] at h5
  refine lt_of_mul_lt_mul_left (a := 1 + η) ?_ hη1.le
  linarith

lemma F_pos {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Id2 μ) {x : ℝ} (hx : 0 < x) :
    0 < μ.real (Iic x) := by
  refine lt_of_lt_of_le ?_ (cdf_low h hx)
  have := L_pos (nonneg_supp h) (show 0 ≤ 4 / x by positivity)
  positivity

lemma F_lt {μ : Measure ℝ} [IsProbabilityMeasure μ] {x y : ℝ} (hxy : x < y) :
    μ.real (Iic x) ≤ μ.real (Iio y) :=
  measureReal_mono (Iic_subset_Iio.2 hxy)

/-- The case of an infinite limit gives the point mass. -/
lemma case_inf {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Id2 μ)
    (hQ : Tendsto (fun t => t * L μ t) atTop atTop) : μ = Measure.dirac 0 := by
  have h0 := nonneg_supp h
  have hpos : ∀ x, 0 < x → 0 < μ.real (Iio x) := fun x hx =>
    (F_pos h (half_pos hx)).trans_le (F_lt (half_lt_self hx))
  have h1 : ∀ r, 0 < r → ∀ x, 0 < x → Er r x ≤ μ.real (Iio x) := by
    intro r hr x hx
    by_contra hcon
    push Not at hcon
    refine min_arg h hr hpos hx hcon fun c hc => ?_
    have h2 := (tendsto_inv_nhdsGT_zero.const_mul_atTop (show (0 : ℝ) < 8 by norm_num)).eventually
      (hQ.eventually_gt_atTop (16 * (r + 1)))
    filter_upwards [h2, self_mem_nhdsWithin] with y hy hy0
    have hy0 : 0 < y := hy0
    have h3 := (cdf_low h (half_pos hy0)).trans (F_lt (half_lt_self hy0))
    have e : 4 / (y / 2) = 8 * y⁻¹ := by field_simp; norm_num
    rw [e] at h3
    have h4 : 1 / 2 * (y / 2 / 4) * (16 * (r + 1))
        < 1 / 2 * (y / 2 / 4) * (8 * y⁻¹ * L μ (8 * y⁻¹)) :=
      mul_lt_mul_of_pos_left hy (by positivity)
    have h5 := Er_le_mul (r := r) hy0.le
    have h6 := Er_nonneg hr y
    nlinarith
  have h2 : ∀ x, 0 < x → 1 ≤ μ.real (Iic x) := by
    intro x hx
    have h3 : Tendsto (fun r => Er r x) atTop (𝓝 1) := by
      refine (Er_top hx).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with r hr
      rw [Er, Er, if_pos hr, if_pos hx.le, mul_comm]
    refine le_trans (le_of_tendsto h3 ?_) (measureReal_mono Iio_subset_Iic_self)
    filter_upwards [eventually_gt_atTop 0] with r hr
    exact h1 r hr x hx
  have h3 : 1 ≤ μ.real (Iic 0) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨y, hy, hy0⟩ := (((cdf_usc hcon).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    linarith [h2 y hy0]
  have h4 : μ (Ioi 0) = 0 := by
    have h5 := probReal_compl_eq_one_sub (μ := μ) (measurableSet_Iic (a := (0 : ℝ)))
    rw [compl_Iic] at h5
    have h6 : μ.real (Ioi 0) = 0 := le_antisymm (by linarith) measureReal_nonneg
    rwa [measureReal_eq_zero_iff] at h6
  have h5 : (id : ℝ → ℝ) =ᵐ[μ] fun _ => 0 := by
    have h6 : ∀ᵐ y ∂μ, y ≤ 0 := by
      rw [ae_iff]; convert h4 using 2; ext; simp
    filter_upwards [ae_nonneg h0, h6] with y h7 h8
    exact le_antisymm h8 h7
  have h6 : μ.map id = μ.map fun _ => (0 : ℝ) := Measure.map_congr h5
  rw [Measure.map_id, Measure.map_const, measure_univ, one_smul] at h6
  exact h6

/-- The case of a finite limit gives the exponential law. -/
lemma case_fin {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Id2 μ) {Q : ℝ}
    (hQ : Tendsto (fun t => t * L μ t) atTop (𝓝 Q)) : 0 < Q ∧ μ = expMeasure Q := by
  have h0 := nonneg_supp h
  have hle : ∀ t, 0 < t → t * L μ t ≤ Q := by
    intro t ht
    refine ge_of_tendsto hQ ?_
    filter_upwards [eventually_ge_atTop t] with s hs
    exact g_mono h ht hs
  have hQ0 : 0 < Q := lt_of_lt_of_le (mul_pos one_pos (L_pos h0 zero_le_one)) (hle 1 one_pos)
  have hpos : ∀ x, 0 < x → 0 < μ.real (Iio x) := fun x hx =>
    (F_pos h (half_pos hx)).trans_le (F_lt (half_lt_self hx))
  have hzero : μ.real (Iic 0) = 0 := by
    refine le_antisymm ?_ measureReal_nonneg
    have h1 : Tendsto (fun y : ℝ => (Q + 1) * y) (𝓝[>] 0) (𝓝 ((Q + 1) * 0)) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    rw [mul_zero] at h1
    refine ge_of_tendsto h1 ?_
    filter_upwards [kar_up h0 hQ0 hQ hle (lt_add_one Q), self_mem_nhdsWithin] with y hy hy0
    exact (measureReal_mono (Iic_subset_Iic.2 (le_of_lt hy0))).trans hy.le
  have hlow : ∀ x, 0 < x → Er Q x ≤ μ.real (Iio x) := by
    intro x hx
    by_contra hcon
    push Not at hcon
    refine min_arg h hQ0 hpos hx hcon fun c hc => ?_
    rcases le_or_gt c 0 with hc0 | hc0
    · filter_upwards [self_mem_nhdsWithin] with y hy0
      exact (mul_nonpos_of_nonpos_of_nonneg hc0 (Er_nonneg hQ0 y)).trans_lt (hpos y hy0)
    · set θ := (c + 1) / 2 with hθ
      have hθ0 : 0 < θ := by positivity
      have hθ1 : θ < 1 := by linarith
      have hq : c * Q / θ < Q := by
        rw [div_lt_iff₀ hθ0]; nlinarith
      have h1 : Tendsto (fun y : ℝ => θ * y) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Tendsto (fun y : ℝ => θ * y) (𝓝[>] 0) (𝓝 (θ * 0)) :=
            (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
          rwa [mul_zero] at this
        · filter_upwards [self_mem_nhdsWithin] with y hy
          exact mul_pos hθ0 hy
      filter_upwards [h1.eventually (kar_low h0 hQ0 hQ hle hq), self_mem_nhdsWithin] with y hy hy0
      have hy0 : 0 < y := hy0
      have h2 : c * Q / θ * (θ * y) = c * (Q * y) := by field_simp
      rw [h2] at hy
      calc c * Er Q y ≤ c * (Q * y) := mul_le_mul_of_nonneg_left (Er_le_mul hy0.le) hc0.le
        _ < _ := hy
        _ ≤ _ := F_lt (by nlinarith)
  have hhigh : ∀ x, 0 < x → μ.real (Iic x) ≤ Er Q x := by
    intro x hx
    by_contra hcon
    push Not at hcon
    refine max_arg h hQ0 hzero hx hcon fun c hc => ?_
    have hq : Q < (1 + c) / 2 * Q := by nlinarith
    have hd : 0 < (c - 1) / ((c + 1) * Q) := by
      have : 0 < c - 1 := by linarith
      positivity
    filter_upwards [kar_up h0 hQ0 hQ hle hq, Ioo_mem_nhdsGT hd] with y hy hy1
    refine hy.trans_le ?_
    have hy0 := hy1.1
    have hy2 := hy1.2
    rw [lt_div_iff₀ (by positivity)] at hy2
    set u := Q * y with hu
    have hu0 : 0 < u := by positivity
    have h1 : u / (1 + u) ≤ Er Q y := by
      rw [Er, if_pos hy0.le, ← hu]
      have h2 : Real.exp (-u) ≤ 1 / (1 + u) := by
        rw [Real.exp_neg, inv_eq_one_div]
        exact one_div_le_one_div_of_le (by linarith) (by linarith [Real.add_one_le_exp u])
      have h3 : u / (1 + u) = 1 - 1 / (1 + u) := by field_simp; ring
      linarith
    have h4 : (1 + c) / 2 * u ≤ c * (u / (1 + u)) := by
      rw [mul_div_assoc', le_div_iff₀ (by linarith)]
      have h5 : u * (c + 1) ≤ c - 1 := by rw [hu]; linarith
      nlinarith
    calc (1 + c) / 2 * Q * y = (1 + c) / 2 * u := by rw [hu]; ring
      _ ≤ _ := h4
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by linarith)
  refine ⟨hQ0, ?_⟩
  have := isProbabilityMeasure_expMeasure hQ0
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x => ?_)
  rw [cdf_eq_real, cdf_eq_real, exp_Iic hQ0]
  rcases le_or_gt x 0 with hx | hx
  · rw [Er_of_nonpos Q hx]
    exact le_antisymm (hzero ▸ measureReal_mono (Iic_subset_Iic.2 hx)) measureReal_nonneg
  · exact le_antisymm (hhigh x hx) ((hlow x hx).trans (measureReal_mono Iio_subset_Iic_self))

theorem core {μ : Measure ℝ} [IsProbabilityMeasure μ] (h : Id2 μ) :
    μ = Measure.dirac 0 ∨ ∃ r : ℝ, 0 < r ∧ μ = expMeasure r := by
  have hmono : Monotone fun t : ℝ => max t 1 * L μ (max t 1) := fun s t hst =>
    g_mono h (lt_of_lt_of_le one_pos (le_max_right _ _)) (max_le_max_right 1 hst)
  have hev : (fun t : ℝ => max t 1 * L μ (max t 1)) =ᶠ[atTop] fun t => t * L μ t := by
    filter_upwards [eventually_ge_atTop 1] with t ht
    rw [max_eq_left ht]
  rcases tendsto_of_monotone hmono with h1 | ⟨Q, h1⟩
  · exact Or.inl (case_inf h (h1.congr' hev))
  · exact Or.inr ⟨Q, case_fin h (h1.congr' hev)⟩

lemma id2_exp {r : ℝ} (hr : 0 < r) : Id2 (expMeasure r) := by
  have := isProbabilityMeasure_expMeasure hr
  have h1 : IsProbabilityMeasure (((expMeasure r).prod (expMeasure r)).map
    (fun p : ℝ × ℝ => max p.1 p.2)) := Measure.isProbabilityMeasure_map (by fun_prop)
  have h2 : IsProbabilityMeasure (((expMeasure r).prod (expMeasure r)).map
    (fun p : ℝ × ℝ => p.1 + p.2 / 2)) := Measure.isProbabilityMeasure_map (by fun_prop)
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x => ?_)
  rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply (by fun_prop) measurableSet_Iic,
    map_measureReal_apply (by fun_prop) measurableSet_Iic]
  have e : (fun p : ℝ × ℝ => max p.1 p.2) ⁻¹' Iic x = Iic x ×ˢ Iic x := by
    ext p
    rw [mem_prod, mem_preimage, mem_Iic, mem_Iic, mem_Iic, max_le_iff]
  rw [e, measureReal_prod_prod, exp_Iic hr]
  have h3 := prod_le' (expMeasure r) (expMeasure r) 2 x
  simp only [exp_Iic hr] at h3
  rw [exp_prod hr] at h3
  rw [← sq, ← h3]
  rfl

lemma id2_dirac : Id2 (Measure.dirac 0) := by
  rw [Id2, Measure.dirac_prod_dirac, Measure.map_dirac' (by fun_prop),
    Measure.map_dirac' (by fun_prop)]
  simp

lemma law_zero_iff {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX : AEMeasurable X P) : P.map X = Measure.dirac 0 ↔ X =ᵐ[P] 0 := by
  constructor
  · intro h
    have h1 : ∀ᵐ y ∂(P.map X), y = 0 := by
      rw [h, ae_dirac_eq]; rfl
    exact ae_of_ae_map hX h1
  · intro h
    rw [Measure.map_congr h]
    change P.map (fun _ => (0 : ℝ)) = _
    rw [Measure.map_const, measure_univ, one_smul]

/-- The case of two variables. -/
lemma pair_iff {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X Y : Ω → ℝ} (hI : IndepFun X Y P) (hXY : IdentDistrib X Y P P) :
    IdentDistrib (fun ω => max (X ω) (Y ω)) (fun ω => X ω + Y ω / 2) P P ↔
      (X =ᵐ[P] 0 ∨ ∃ r : ℝ, 0 < r ∧ P.map X = expMeasure r) := by
  have hX := hXY.aemeasurable_fst
  have hY := hXY.aemeasurable_snd
  have hμ : IsProbabilityMeasure (P.map X) := Measure.isProbabilityMeasure_map hX
  have hjoint : P.map (fun ω => (X ω, Y ω)) = (P.map X).prod (P.map X) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hX hY).1 hI, ← hXY.map_eq]
  have hiff : IdentDistrib (fun ω => max (X ω) (Y ω)) (fun ω => X ω + Y ω / 2) P P ↔
      Id2 (P.map X) := by
    have e1 : ((P.map X).prod (P.map X)).map (fun p : ℝ × ℝ => max p.1 p.2)
        = P.map (fun ω => max (X ω) (Y ω)) := by
      rw [← hjoint, AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hX.prodMk hY)]; rfl
    have e2 : ((P.map X).prod (P.map X)).map (fun p : ℝ × ℝ => p.1 + p.2 / 2)
        = P.map (fun ω => X ω + Y ω / 2) := by
      rw [← hjoint, AEMeasurable.map_map_of_aemeasurable (by fun_prop) (hX.prodMk hY)]; rfl
    rw [Id2, e1, e2]
    exact ⟨fun h => h.map_eq, fun h => ⟨hX.max hY, hX.add (hY.div_const 2), h⟩⟩
  rw [hiff, ← law_zero_iff hX]
  constructor
  · exact core
  · rintro (h | ⟨r, hr, h⟩)
    · rw [h]; exact id2_dirac
    · rw [h]; exact id2_exp hr

/-- The exponential law satisfies the identity for every number of variables. -/
lemma sum_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hI : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) {r : ℝ} (hr : 0 < r)
    (hlaw : ∀ i, P.map (X i) = expMeasure r) (n : ℕ) (x : ℝ) :
    (P.map fun ω => ∑ i ∈ Finset.range (n + 1), X i ω / ((i : ℝ) + 1)).real (Iic x)
      = Er r x ^ (n + 1) := by
  have := isProbabilityMeasure_expMeasure hr
  have hS : ∀ n : ℕ, AEMeasurable
      (fun ω => ∑ i ∈ Finset.range (n + 1), X i ω / ((i : ℝ) + 1)) P := fun n =>
    Finset.aemeasurable_fun_sum _ fun i _ => (hX i).div_const _
  induction n generalizing x with
  | zero => simp [hlaw 0, exp_Iic hr]
  | succ n ih =>
    have hc : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
    have hind : IndepFun (fun ω => ∑ i ∈ Finset.range (n + 1), X i ω / ((i : ℝ) + 1))
        (X (n + 1)) P := by
      have h1 := hI.comp (fun i z => z / ((i : ℝ) + 1)) (fun i => by fun_prop)
      have h2 := h1.indepFun_finsetSum_of_notMem₀ (fun i => (hX i).div_const _)
        (s := Finset.range (n + 1)) (i := n + 1) (by simp)
      have h3 := h2.comp (φ := id) (ψ := fun z => z * (((n + 1 : ℕ) : ℝ) + 1)) measurable_id
        (by fun_prop)
      convert! h3 using 1
      · ext ω; simp
      · ext ω; simp only [Function.comp]; field_simp
    have hprob : IsProbabilityMeasure
        (P.map fun ω => ∑ i ∈ Finset.range (n + 1), X i ω / ((i : ℝ) + 1)) :=
      Measure.isProbabilityMeasure_map (hS n)
    have hj := (indepFun_iff_map_prod_eq_prod_map_map (hS n) (hX (n + 1))).1 hind
    have h4 := prod_le' (P.map fun ω => ∑ i ∈ Finset.range (n + 1), X i ω / ((i : ℝ) + 1))
      (expMeasure r) (((n + 1 : ℕ) : ℝ) + 1) x
    simp only [ih] at h4
    rw [exp_conv hr (n + 1) (Nat.succ_ne_zero n), ← hlaw (n + 1), ← hj,
      map_measureReal_apply_of_aemeasurable ((hS n).prodMk (hX (n + 1)))
        (measurableSet_le (by fun_prop) (by fun_prop))] at h4
    rw [← h4, map_measureReal_apply_of_aemeasurable (hS (n + 1)) measurableSet_Iic]
    congr 1
    ext ω
    simp only [mem_preimage, mem_Iic, mem_ofPred_eq]
    rw [Finset.sum_range_succ _ (n + 1)]

lemma max_law {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hI : iIndepFun X P) (hX : ∀ i, AEMeasurable (X i) P) {r : ℝ} (hr : 0 < r)
    (hlaw : ∀ i, P.map (X i) = expMeasure r) (n : ℕ) (x : ℝ) :
    P.real {ω | (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun i => X i ω) ≤ x}
      = Er r x ^ (n + 1) := by
  have e : {ω | (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun i => X i ω) ≤ x}
      = ⋂ i ∈ Finset.range (n + 1), X i ⁻¹' Iic x := by
    ext ω
    simp only [mem_ofPred_eq, Finset.sup'_le_iff, mem_iInter, mem_preimage, mem_Iic]
  rw [e, Measure.real, (iIndepFun_iff_measure_inter_preimage_eq_mul.1 hI) _
    (sets := fun _ => Iic x) (fun _ _ => measurableSet_Iic),
    ENNReal.toReal_prod]
  have h1 : ∀ i, (P (X i ⁻¹' Iic x)).toReal = Er r x := by
    intro i
    rw [← exp_Iic hr, ← hlaw i, Measure.real, Measure.map_apply_of_aemeasurable (hX i)
      measurableSet_Iic]
  simp [h1]

lemma sup_ae {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → ℝ} (hX : ∀ i, AEMeasurable (X i) P) (n : ℕ) :
    AEMeasurable (fun ω => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun i => X i ω)) P := by
  have h : AEMeasurable ((Finset.range (n + 1)).sup' Finset.nonempty_range_add_one X) P :=
    Finset.sup'_induction Finset.nonempty_range_add_one X (p := fun f => AEMeasurable f P)
      (fun _ hf _ hg => hf.sup hg) (fun i _ => hX i)
  convert! h using 1
  ext ω
  rw [Finset.sup'_apply]

lemma seq_iff {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} (hI : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P) :
    (∀ n : ℕ, IdentDistrib
      (fun ω => (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun i => X i ω))
      (fun ω => ∑ i ∈ Finset.range (n + 1), X i ω / ((i : ℝ) + 1)) P P) ↔
      (X 0 =ᵐ[P] 0 ∨ ∃ r : ℝ, 0 < r ∧ P.map (X 0) = expMeasure r) := by
  have hX : ∀ i, AEMeasurable (X i) P := fun i => (hid i).aemeasurable_fst
  have hS : ∀ n : ℕ, AEMeasurable
      (fun ω => ∑ i ∈ Finset.range (n + 1), X i ω / ((i : ℝ) + 1)) P := fun n =>
    Finset.aemeasurable_fun_sum _ fun i _ => (hX i).div_const _
  constructor
  · intro h
    refine (pair_iff (hI.indepFun zero_ne_one) (hid 1).symm).1 ?_
    have h1 := h 1
    convert! h1 using 1
    · ext ω
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      norm_num
  · rintro (h | ⟨r, hr, h⟩) n
    · refine ⟨sup_ae hX n, hS n, Measure.map_congr ?_⟩
      have h1 : ∀ i, X i =ᵐ[P] 0 := fun i =>
        (law_zero_iff (hX i)).1 (((hid i).map_eq).trans ((law_zero_iff (hX 0)).2 h))
      filter_upwards [ae_all_iff.2 h1] with ω hω
      simp [hω]
    · have hlaw : ∀ i, P.map (X i) = expMeasure r := fun i => ((hid i).map_eq).trans h
      refine ⟨sup_ae hX n, hS n, ?_⟩
      have p1 := Measure.isProbabilityMeasure_map (sup_ae hX n)
      have p2 := Measure.isProbabilityMeasure_map (hS n)
      refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x => ?_)
      rw [cdf_eq_real, cdf_eq_real, sum_law hI hX hr hlaw,
        map_measureReal_apply_of_aemeasurable (sup_ae hX n) measurableSet_Iic]
      exact max_law hI hX hr hlaw n x

end OMA.P489163

theorem OMA.solution : type_of% @OMA.S_mo_489163_c2.main :=
  ⟨fun _ _ _ _ _ _ hI hXY => OMA.P489163.pair_iff hI hXY,
    fun _ _ _ _ _ hI hid => OMA.P489163.seq_iff hI hid⟩
