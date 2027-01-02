import OMAStatements.S_arxiv_1909_07513_c2
import Mathlib

/-!
Proof of arxiv-1909.07513-c2, the statistical query lower bound for the spiked transport model.

Source of the result: Jonathan Niles-Weed and Philippe Rigollet, Estimation of Wasserstein distances in the Spiked
Transport Model, https://arxiv.org/abs/1909.07513 (Theorems 5 and 12). As in the paper, a non-Gaussian one-dimensional
distribution is planted in a hidden direction of a standard Gaussian, and the planted distributions are almost
uncorrelated. The planted distribution used here is simpler than the moment-matching one of the paper: for a sign
vector w in {1, -1}^d the density with respect to the standard Gaussian is 1 + (cos ⟪w, x⟫ - exp (-d/2)) / 2 (a smooth
relative of the periodic distributions of the continuous learning-with-errors problem).

1. All the Gaussian integrals come from one formula, ∫ exp ⟪a, x⟫ cos ⟪b, x⟫ = exp ((|a|^2 - |b|^2) / 2) cos ⟪a, b⟫.
2. The planted distribution and the Gaussian form a spiked pair with the line of w as spike, and both are
   centred and 1-subgaussian.
3. The test function cos ⟪w, x⟫ / √d is 1-Lipschitz and separates the two distributions: W_p ≥ 0.09 / √d.
4. The correlation of the perturbations of w and w' is exp (-d) (cosh ⟪w, w'⟫ - 1) / 4, and its sum over all w' is at
   most 2^d exp (-d/2) / 4. Hence one query with tolerance 1/t distinguishes at most t^2 2^d exp (-d/2) / 4 sign
   vectors from the Gaussian.
5. An oracle that answers with the Gaussian mean whenever the tolerance allows forces a successful algorithm to
   distinguish each sign vector with probability at least 1/3, so q t^2 exp (-d/2) / 4 ≥ 1/3; with t = 2^(d/6) this
   gives q ≥ 2^(d/6).
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace OMA.S_arxiv_1909_07513_c2

/-- The standard Gaussian measure on `ℝ^d`. -/
noncomputable abbrev Q (d : ℕ) : Measure (E d) := stdGaussian (E d)

lemma gcexp {d : ℕ} (z : Fin d → ℂ) :
    ∫ x : E d, Complex.exp (∑ i, z i * ((x i : ℝ) : ℂ)) ∂(Q d) = Complex.exp (∑ i, z i ^ 2 / 2) := by
  rw [Q, ← map_pi_eq_stdGaussian, integral_map (by fun_prop) (Measurable.aestronglyMeasurable (by fun_prop))]
  simp only [Complex.exp_sum]
  rw [integral_fintype_prod_eq_prod (𝕜 := ℂ) (fun i (y : ℝ) => Complex.exp (z i * (y : ℂ)))]
  refine Finset.prod_congr rfl fun i _ => ?_
  have := complexMGF_id_gaussianReal (μ := 0) (v := 1) (z i)
  simpa [complexMGF] using this

lemma gint {d : ℕ} (a b : E d) :
    Integrable (fun x : E d => Real.exp ⟪a, x⟫ * Real.cos ⟪b, x⟫) (Q d) ∧
    ∫ x : E d, Real.exp ⟪a, x⟫ * Real.cos ⟪b, x⟫ ∂(Q d)
      = Real.exp ((‖a‖ ^ 2 - ‖b‖ ^ 2) / 2) * Real.cos ⟪a, b⟫ := by
  set F : E d → ℂ := fun x =>
    Complex.exp (∑ i, ((a i : ℂ) + (b i : ℂ) * Complex.I) * ((x i : ℝ) : ℂ)) with hF
  have h1 : ∀ x, F x = Complex.exp (((⟪a, x⟫ : ℝ) : ℂ) + ((⟪b, x⟫ : ℝ) : ℂ) * Complex.I) := by
    intro x
    simp only [F, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    push_cast
    congr 1
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have h2 : ∫ x, F x ∂(Q d)
      = Complex.exp ((((‖a‖ ^ 2 - ‖b‖ ^ 2) / 2 : ℝ) : ℂ) + ((⟪a, b⟫ : ℝ) : ℂ) * Complex.I) := by
    rw [gcexp]
    congr 1
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    push_cast
    rw [← Finset.sum_sub_distrib, Finset.sum_div, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have := Complex.I_sq
    linear_combination ((b i : ℂ) ^ 2 / 2) * this
  have hint : Integrable F (Q d) := by
    by_contra h
    have := integral_undef h
    rw [h2] at this
    exact Complex.exp_ne_zero _ this
  have h3 : ∀ x, RCLike.re (F x) = Real.exp ⟪a, x⟫ * Real.cos ⟪b, x⟫ := by
    intro x
    rw [h1]
    simp [Complex.exp_re]
  constructor
  · have := hint.re
    simpa only [h3] using this
  · have := integral_re hint
    simp only [h3] at this
    rw [this, h2]
    simp only [RCLike.re_eq_complex_re, Complex.exp_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    simp

lemma gcos {d : ℕ} (b : E d) :
    Integrable (fun x : E d => Real.cos ⟪b, x⟫) (Q d) ∧
    ∫ x : E d, Real.cos ⟪b, x⟫ ∂(Q d) = Real.exp (-‖b‖ ^ 2 / 2) := by
  have := gint (0 : E d) b
  simpa using this

/-- The perturbation: half of the centred cosine in the direction `w`. -/
noncomputable def h {d : ℕ} (w x : E d) : ℝ := (Real.cos ⟪w, x⟫ - Real.exp (-‖w‖ ^ 2 / 2)) / 2

lemma h_bd {d : ℕ} (w x : E d) : -1 ≤ h w x ∧ h w x ≤ 1 := by
  have h1 := Real.neg_one_le_cos ⟪w, x⟫
  have h2 := Real.cos_le_one ⟪w, x⟫
  have h3 := Real.exp_pos (-‖w‖ ^ 2 / 2)
  have h4 : Real.exp (-‖w‖ ^ 2 / 2) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖w‖])
  unfold h
  constructor <;> linarith

lemma h_meas {d : ℕ} (w : E d) : Measurable (h w) := by
  unfold h
  fun_prop

lemma h_int {d : ℕ} (w : E d) : Integrable (h w) (Q d) :=
  Integrable.of_bound (h_meas w).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_le]; exact h_bd w x)

lemma h_zero {d : ℕ} (w : E d) : ∫ x, h w x ∂(Q d) = 0 := by
  unfold h
  rw [integral_div, integral_sub (gcos w).1 (integrable_const _), (gcos w).2]
  simp

lemma hh {d : ℕ} (w w' : E d) : ∫ x, h w x * h w' x ∂(Q d)
    = (Real.exp (-‖w + w'‖ ^ 2 / 2) + Real.exp (-‖w - w'‖ ^ 2 / 2)) / 8
      - Real.exp (-‖w‖ ^ 2 / 2) * Real.exp (-‖w'‖ ^ 2 / 2) / 4 := by
  have e : ∀ x, h w x * h w' x = (Real.cos ⟪w + w', x⟫ / 8 + Real.cos ⟪w - w', x⟫ / 8)
      - (Real.exp (-‖w'‖ ^ 2 / 2) / 2 * h w x + Real.exp (-‖w‖ ^ 2 / 2) / 2 * h w' x)
      - Real.exp (-‖w‖ ^ 2 / 2) * Real.exp (-‖w'‖ ^ 2 / 2) / 4 := by
    intro x
    unfold h
    rw [inner_add_left, inner_sub_left, Real.cos_add, Real.cos_sub]
    ring
  simp_rw [e]
  have i1 := (gcos (w + w')).1.div_const 8
  have i2 := (gcos (w - w')).1.div_const 8
  have i3 := (h_int w).const_mul (Real.exp (-‖w'‖ ^ 2 / 2) / 2)
  have i4 := (h_int w').const_mul (Real.exp (-‖w‖ ^ 2 / 2) / 2)
  have i5 : Integrable (fun x : E d => Real.cos ⟪w + w', x⟫ / 8 + Real.cos ⟪w - w', x⟫ / 8) (Q d) := i1.add i2
  have i6 : Integrable (fun x : E d => Real.exp (-‖w'‖ ^ 2 / 2) / 2 * h w x
    + Real.exp (-‖w‖ ^ 2 / 2) / 2 * h w' x) (Q d) := i3.add i4
  have i7 : Integrable (fun x : E d => Real.cos ⟪w + w', x⟫ / 8 + Real.cos ⟪w - w', x⟫ / 8
    - (Real.exp (-‖w'‖ ^ 2 / 2) / 2 * h w x + Real.exp (-‖w‖ ^ 2 / 2) / 2 * h w' x)) (Q d) := i5.sub i6
  rw [integral_sub i7 (integrable_const _), integral_sub i5 i6, integral_add i1 i2, integral_add i3 i4,
    integral_const_mul, integral_const_mul, h_zero, h_zero, integral_div, integral_div,
    (gcos _).2, (gcos _).2]
  simp
  ring

/-- The planted distribution: density `1 + κ h` with respect to the standard Gaussian. -/
noncomputable def PP {d : ℕ} (κ : ℝ) (w : E d) : Measure (E d) :=
  (Q d).withDensity (fun x => ENNReal.ofReal (1 + κ * h w x))

lemma PP_zero {d : ℕ} (w : E d) : PP 0 w = Q d := by
  simp [PP]

lemma dens_nonneg {d : ℕ} {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (w x : E d) : 0 ≤ 1 + κ * h w x := by
  have := h_bd w x
  nlinarith

lemma dens_meas {d : ℕ} (κ : ℝ) (w : E d) : Measurable (fun x => ENNReal.ofReal (1 + κ * h w x)) := by
  have := h_meas w
  fun_prop

lemma intPP {d : ℕ} {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (w : E d) (F : E d → ℝ) :
    ∫ x, F x ∂(PP κ w) = ∫ x, (1 + κ * h w x) * F x ∂(Q d) := by
  rw [PP, integral_withDensity_eq_integral_toReal_smul (dens_meas κ w) (by simp)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp [ENNReal.toReal_ofReal (dens_nonneg h0 h1 w x)]

lemma PP_prob {d : ℕ} {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (w : E d) : IsProbabilityMeasure (PP κ w) := by
  constructor
  have i1 : Integrable (fun x : E d => 1 + κ * h w x) (Q d) := (integrable_const _).add ((h_int w).const_mul κ)
  rw [PP, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal i1
      (Filter.Eventually.of_forall (dens_nonneg h0 h1 w))]
  rw [integral_add (integrable_const _) ((h_int w).const_mul κ), integral_const_mul, h_zero]
  simp

lemma PP_le {d : ℕ} {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (w : E d) : PP κ w ≤ (2 : ℝ≥0∞) • Q d := by
  rw [PP, ← withDensity_const]
  refine withDensity_mono (Filter.Eventually.of_forall fun x => ?_)
  have := h_bd w x
  calc ENNReal.ofReal (1 + κ * h w x) ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by nlinarith)
    _ = 2 := by simp

lemma PP_mean {d : ℕ} {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (w u : E d) : ∫ x, ⟪u, x⟫ ∂(PP κ w) = 0 := by
  rw [intPP h0 h1]
  have hm : (Q d).map (fun x => -x) = Q d := stdGaussian_map (LinearIsometryEquiv.neg ℝ)
  have hF : Measurable (fun x : E d => (1 + κ * h w x) * ⟪u, x⟫) := by
    have := h_meas w
    fun_prop
  have h2 := integral_map (μ := Q d) (φ := fun x : E d => -x) (by fun_prop)
    (f := fun x : E d => (1 + κ * h w x) * ⟪u, x⟫) hF.aestronglyMeasurable
  rw [hm] at h2
  have h3 : ∀ x : E d, (1 + κ * h w (-x)) * ⟪u, -x⟫ = -((1 + κ * h w x) * ⟪u, x⟫) := by
    intro x
    simp [h, inner_neg_right]
  simp_rw [h3, integral_neg] at h2
  linarith

lemma PP_subg {d : ℕ} {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (w : E d) : CentredSubgaussian 1 (PP κ w) := by
  intro u hu
  refine ⟨PP_mean h0 h1 w u, ?_⟩
  have hi : ∀ t : ℝ, Integrable (fun x : E d => Real.exp (t * (⟪u, x⟫))) (Q d) := by
    intro t
    have := (gint (t • u) (0 : E d)).1
    simpa [inner_smul_left] using this
  constructor
  · intro t
    exact ((hi t).smul_measure (by simp : (2 : ℝ≥0∞) ≠ ∞)).mono_measure (PP_le h0 h1 w)
  · intro t
    rw [mgf, intPP h0 h1]
    have e : ∀ x : E d, (1 + κ * h w x) * Real.exp (t * (⟪u, x⟫))
        = (1 - κ * Real.exp (-‖w‖ ^ 2 / 2) / 2) * (Real.exp ⟪t • u, x⟫ * Real.cos ⟪(0 : E d), x⟫)
          + κ / 2 * (Real.exp ⟪t • u, x⟫ * Real.cos ⟪w, x⟫) := by
      intro x
      simp [h, inner_smul_left]
      ring
    simp_rw [e]
    rw [integral_add ((gint _ _).1.const_mul _) ((gint _ _).1.const_mul _), integral_const_mul,
      integral_const_mul, (gint _ _).2, (gint _ _).2]
    have hn : ‖t • u‖ ^ 2 = t ^ 2 := by rw [norm_smul, hu]; simp
    have hs : Real.exp ((t ^ 2 - ‖w‖ ^ 2) / 2) = Real.exp (t ^ 2 / 2) * Real.exp (-‖w‖ ^ 2 / 2) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hn, hs]
    have h2 := Real.cos_le_one ⟪t • u, w⟫
    have h3 := Real.exp_pos (-‖w‖ ^ 2 / 2)
    have h4 := Real.exp_pos (t ^ 2 / 2)
    simp only [norm_zero, inner_zero_right, Real.cos_zero, NNReal.coe_one, one_mul]
    have h5 : κ / 2 * (Real.exp (t ^ 2 / 2) * Real.exp (-‖w‖ ^ 2 / 2) * Real.cos ⟪t • u, w⟫)
        ≤ κ / 2 * (Real.exp (t ^ 2 / 2) * Real.exp (-‖w‖ ^ 2 / 2) * 1) := by gcongr
    have h6 : Real.exp ((t ^ 2 - 0 ^ 2) / 2) = Real.exp (t ^ 2 / 2) := by congr 1; ring
    rw [h6]
    nlinarith

/-- The linear map that takes the spike component of the first point and the orthogonal component of the second. -/
noncomputable def LL {d : ℕ} (U : Submodule ℝ (E d)) (z : E d × E d) : E d :=
  U.starProjection z.1 + (z.2 - U.starProjection z.2)

lemma LL_meas {d : ℕ} (U : Submodule ℝ (E d)) : Measurable (LL U) := by
  unfold LL
  fun_prop

lemma LL_map {d : ℕ} (U : Submodule ℝ (E d)) : ((Q d).prod (Q d)).map (LL U) = Q d := by
  have : IsProbabilityMeasure (((Q d).prod (Q d)).map (LL U)) :=
    Measure.isProbabilityMeasure_map (LL_meas U).aemeasurable
  apply Measure.ext_of_charFun
  ext t
  rw [charFun_apply, integral_map (LL_meas U).aemeasurable (Measurable.aestronglyMeasurable (by fun_prop))]
  have e : ∀ z : E d × E d, Complex.exp (((⟪LL U z, t⟫ : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((⟪z.1, U.starProjection t⟫ : ℝ) : ℂ) * Complex.I)
        * Complex.exp (((⟪z.2, t - U.starProjection t⟫ : ℝ) : ℂ) * Complex.I) := by
    intro z
    rw [← Complex.exp_add]
    congr 1
    rw [LL, inner_add_left, inner_sub_left, inner_sub_right,
      Submodule.inner_starProjection_left_eq_right, Submodule.inner_starProjection_left_eq_right]
    push_cast
    ring
  simp_rw [e]
  rw [integral_prod_mul (fun x : E d => Complex.exp (((⟪x, U.starProjection t⟫ : ℝ) : ℂ) * Complex.I))
    (fun x : E d => Complex.exp (((⟪x, t - U.starProjection t⟫ : ℝ) : ℂ) * Complex.I)),
    ← charFun_apply, ← charFun_apply, charFun_stdGaussian, charFun_stdGaussian, charFun_stdGaussian,
    ← Complex.exp_add]
  congr 1
  have hp : ‖t‖ ^ 2 = ‖U.starProjection t‖ ^ 2 + ‖t - U.starProjection t‖ ^ 2 := by
    have h0 : ⟪U.starProjection t, t - U.starProjection t⟫ = 0 :=
      (Submodule.mem_orthogonal _ _).1 (U.sub_starProjection_mem_orthogonal t) _ (U.starProjection_apply_mem t)
    have h1 := norm_add_sq_real (U.starProjection t) (t - U.starProjection t)
    rw [h0, add_sub_cancel] at h1
    linarith
  have hp' : ((‖t‖ : ℝ) : ℂ) ^ 2 = ((‖U.starProjection t‖ : ℝ) : ℂ) ^ 2
      + ((‖t - U.starProjection t‖ : ℝ) : ℂ) ^ 2 := by exact_mod_cast hp
  rw [hp']
  ring

lemma map_dens {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (μ : Measure α) (L : α → β)
    (hL : Measurable L) (g : β → ℝ≥0∞) (hg : Measurable g) :
    (μ.withDensity (fun x => g (L x))).map L = (μ.map L).withDensity g := by
  ext s hs
  rw [Measure.map_apply hL hs, withDensity_apply _ (hL hs), withDensity_apply _ hs, setLIntegral_map hs hg hL]

lemma PP_spiked {d : ℕ} {κ : ℝ} (h0 : 0 ≤ κ) (h1 : κ ≤ 1) (w : E d) (hw : w ≠ 0) :
    Spiked 1 (PP κ w) (Q d) := by
  have := PP_prob h0 h1 w
  set U : Submodule ℝ (E d) := ℝ ∙ w with hU
  have hP : ((PP κ w).prod (Q d)).map (LL U) = PP κ w := by
    have hh : ∀ z : E d × E d, h w (LL U z) = h w z.1 := by
      intro z
      have hwU : w ∈ U := Submodule.mem_span_singleton_self w
      have e1 : ⟪w, LL U z⟫ = ⟪w, z.1⟫ := by
        rw [LL, inner_add_right, (Submodule.mem_orthogonal _ _).1 (U.sub_starProjection_mem_orthogonal z.2) w hwU,
          ← Submodule.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.2 hwU, add_zero]
      simp only [h, e1]
    have e2 : (PP κ w).prod (Q d)
        = ((Q d).prod (Q d)).withDensity (fun z => ENNReal.ofReal (1 + κ * h w (LL U z))) := by
      simp_rw [hh]
      rw [PP, prod_withDensity_left (dens_meas κ w)]
    rw [e2, map_dens _ _ (LL_meas U) (fun x => ENNReal.ofReal (1 + κ * h w x)) (dens_meas κ w), LL_map, PP]
  have key : ∀ (ν : Measure (E d)) (f : E d × E d → E d), Measurable f →
      (((PP κ w).prod (Q d)).map f = ν) → (ν.prod (Q d)).map (LL U) = ν → 
      (((PP κ w).prod (Q d)).prod (Q d)).map (fun ω => U.starProjection (f ω.1) + (ω.2 - U.starProjection ω.2))
        = ν := by
    intro ν f hf h2 h3
    have e : (fun ω : (E d × E d) × E d => U.starProjection (f ω.1) + (ω.2 - U.starProjection ω.2))
        = LL U ∘ Prod.map f id := rfl
    rw [e, ← Measure.map_map (LL_meas U) (hf.prodMap measurable_id), ← Measure.map_prod_map _ _ hf measurable_id,
      Measure.map_id, h2, h3]
  refine ⟨U, (E d × E d) × E d, inferInstance, ((PP κ w).prod (Q d)).prod (Q d),
    fun ω => U.starProjection ω.1.1, fun ω => U.starProjection ω.1.2, fun ω => ω.2 - U.starProjection ω.2,
    finrank_span_singleton hw, inferInstance, by fun_prop, by fun_prop, by fun_prop,
    Filter.Eventually.of_forall fun ω => U.starProjection_apply_mem _,
    Filter.Eventually.of_forall fun ω => U.starProjection_apply_mem _,
    Filter.Eventually.of_forall fun ω => U.sub_starProjection_mem_orthogonal _, ?_, ?_, ?_⟩
  · exact indepFun_prod (X := fun z : E d × E d => (U.starProjection z.1, U.starProjection z.2))
      (Y := fun z : E d => z - U.starProjection z) (by fun_prop) (by fun_prop)
  · exact (key _ Prod.fst measurable_fst (by simp) hP).symm
  · exact (key _ Prod.snd measurable_snd (by simp) (LL_map U)).symm

/-- The sign vectors. -/
noncomputable def sv {d : ℕ} (s : Fin d → ℤˣ) : E d := WithLp.toLp 2 (fun i => ((s i : ℤ) : ℝ))

lemma sv_inner {d : ℕ} (s s' : Fin d → ℤˣ) : ⟪sv s, sv s'⟫ = ∑ i, ((s i : ℤ) : ℝ) * ((s' i : ℤ) : ℝ) := by
  simp [sv, PiLp.inner_apply, mul_comm]

lemma sv_norm {d : ℕ} (s : Fin d → ℤˣ) : ‖sv s‖ ^ 2 = d := by
  rw [← real_inner_self_eq_norm_sq, sv_inner]
  have : ∀ i, ((s i : ℤ) : ℝ) * ((s i : ℤ) : ℝ) = 1 := by
    intro i
    rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]
  simp [this]

lemma exp_sum {d : ℕ} (c : Fin d → ℝ) :
    ∑ s' : Fin d → ℤˣ, Real.exp (∑ i, c i * ((s' i : ℤ) : ℝ)) = ∏ i, (2 * Real.cosh (c i)) := by
  have h1 : ∀ i, 2 * Real.cosh (c i) = ∑ u : ℤˣ, Real.exp (c i * ((u : ℤ) : ℝ)) := by
    intro i
    rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide), Real.cosh_eq]
    simp
    ring
  simp_rw [h1, Real.exp_sum]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma cosh_sum {d : ℕ} (s : Fin d → ℤˣ) :
    ∑ s' : Fin d → ℤˣ, Real.cosh ⟪sv s, sv s'⟫ = (2 * Real.cosh 1) ^ d := by
  have h1 : ∀ i, Real.cosh ((s i : ℤ) : ℝ) = Real.cosh 1 := by
    intro i
    rcases Int.units_eq_one_or (s i) with h | h <;> simp [h]
  have e1 := exp_sum (fun i => ((s i : ℤ) : ℝ))
  have e2 := exp_sum (fun i => -((s i : ℤ) : ℝ))
  simp only [Real.cosh_neg, h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e1 e2
  simp_rw [Real.cosh_eq ⟪sv s, sv _⟫, sv_inner, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.sum_neg_distrib,
    ← neg_mul]
  rw [e1, e2]
  ring

lemma corr {d : ℕ} (s s' : Fin d → ℤˣ) :
    ∫ x, h (sv s) x * h (sv s') x ∂(Q d) = Real.exp (-d) / 4 * (Real.cosh ⟪sv s, sv s'⟫ - 1) := by
  rw [hh, norm_add_sq_real, norm_sub_sq_real, sv_norm, sv_norm, Real.cosh_eq, ← Real.exp_add]
  have e1 : Real.exp (-((d : ℝ) + 2 * ⟪sv s, sv s'⟫ + d) / 2) = Real.exp (-d) * Real.exp (-⟪sv s, sv s'⟫) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 : Real.exp (-((d : ℝ) - 2 * ⟪sv s, sv s'⟫ + d) / 2) = Real.exp (-d) * Real.exp (⟪sv s, sv s'⟫) := by
    rw [← Real.exp_add]; congr 1; ring
  have e3 : Real.exp (-(d : ℝ) / 2 + -(d : ℝ) / 2) = Real.exp (-d) := by congr 1; ring
  rw [e1, e2, e3]
  ring

/-- The bound on the sums of correlations. -/
noncomputable def BB (d : ℕ) : ℝ := 2 ^ d * Real.exp (-d / 2) / 4

lemma corr_nonneg {d : ℕ} (s s' : Fin d → ℤˣ) : 0 ≤ ∫ x, h (sv s) x * h (sv s') x ∂(Q d) := by
  rw [corr]
  have := Real.one_le_cosh ⟪sv s, sv s'⟫
  have := Real.exp_pos (-(d : ℝ))
  exact mul_nonneg (by positivity) (by linarith)

lemma corr_sum {d : ℕ} (s : Fin d → ℤˣ) : ∑ s', ∫ x, h (sv s) x * h (sv s') x ∂(Q d) ≤ BB d := by
  simp_rw [corr]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, cosh_sum]
  have h1 : Real.cosh 1 ≤ Real.exp (1 / 2) := by
    have := Real.cosh_le_exp_half_sq 1
    simpa using this
  have h2 : (2 * Real.cosh 1) ^ d ≤ 2 ^ d * Real.exp (d / 2) := by
    rw [mul_pow]
    have : Real.exp ((d : ℝ) / 2) = Real.exp (1 / 2) ^ d := by
      rw [← Real.exp_nat_mul]; congr 1; ring
    rw [this]
    have := Real.cosh_pos 1
    gcongr
  have h3 := Real.exp_pos (-(d : ℝ))
  have h4 : (0 : ℝ) ≤ ∑ _s' : Fin d → ℤˣ, (1 : ℝ) := by positivity
  have h5 : Real.exp (-(d : ℝ)) * Real.exp (d / 2) = Real.exp (-d / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Real.exp (-(d : ℝ)) / 4 * ((2 * Real.cosh 1) ^ d - ∑ _s' : Fin d → ℤˣ, (1 : ℝ))
      ≤ Real.exp (-(d : ℝ)) / 4 * (2 ^ d * Real.exp (d / 2)) := by gcongr; linarith
    _ = 2 ^ d * (Real.exp (-(d : ℝ)) * Real.exp (d / 2)) / 4 := by ring
    _ = BB d := by rw [h5, BB]

/-- The sign vectors that the query `f` distinguishes at tolerance `1/t`. -/
noncomputable def Dist {d : ℕ} (t : ℝ) (f : E d → ℝ) : Finset (Fin d → ℤˣ) :=
  Finset.univ.filter (fun s => ¬ |∫ x, f x ∂(PP 1 (sv s)) - ∫ x, f x ∂(Q d)| ≤ 1 / t)

lemma dist_card {d : ℕ} {t : ℝ} (ht : 0 < t) (f : E d → ℝ) (hf : Measurable f) (h01 : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    ((Dist t f).card : ℝ) ≤ t ^ 2 * BB d := by
  set D := Dist t f with hD
  have hfi : Integrable f (Q d) := Integrable.of_bound hf.aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(h01 x).1, (h01 x).2])
  have hfb : ∀ x, ‖f x‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [(h01 x).1, (h01 x).2]
  have hfh : ∀ s : Fin d → ℤˣ, Integrable (fun x => f x * h (sv s) x) (Q d) := fun s =>
    (h_int (sv s)).bdd_mul hf.aestronglyMeasurable (Filter.Eventually.of_forall hfb)
  have hδ : ∀ s : Fin d → ℤˣ, ∫ x, f x ∂(PP 1 (sv s)) - ∫ x, f x ∂(Q d) = ∫ x, f x * h (sv s) x ∂(Q d) := by
    intro s
    rw [intPP zero_le_one le_rfl]
    have : ∀ x, (1 + 1 * h (sv s) x) * f x = f x + f x * h (sv s) x := fun x => by ring
    simp_rw [this]
    rw [integral_add hfi (hfh s)]
    ring
  set δ : (Fin d → ℤˣ) → ℝ := fun s => ∫ x, f x * h (sv s) x ∂(Q d) with hδdef
  set σ : (Fin d → ℤˣ) → ℝ := fun s => if 0 ≤ δ s then 1 else -1 with hσ
  have hσδ : ∀ s, σ s * δ s = |δ s| := by
    intro s
    by_cases h : 0 ≤ δ s
    · simp [hσ, h, abs_of_nonneg h]
    · simp [hσ, h, abs_of_neg (not_le.1 h)]
  have hσσ : ∀ s s', σ s * σ s' ≤ 1 := by
    intro s s'
    simp only [hσ]
    split_ifs <;> norm_num
  set H : E d → ℝ := fun x => ∑ s ∈ D, σ s * h (sv s) x with hH
  have hhh : ∀ s s' : Fin d → ℤˣ, Integrable (fun x => h (sv s) x * h (sv s') x) (Q d) := fun s s' =>
    (h_int (sv s')).bdd_mul (c := 1) (h_meas _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_le]; exact h_bd _ x)
  have fH : ∀ x, f x * H x = ∑ s ∈ D, σ s * (f x * h (sv s) x) := by
    intro x
    simp only [hH, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  have HH : ∀ x, H x ^ 2 = ∑ s ∈ D, ∑ s' ∈ D, σ s * σ s' * (h (sv s) x * h (sv s') x) := by
    intro x
    simp only [hH, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun s' _ => by ring
  have i1 : Integrable (fun x => f x * H x) (Q d) := by
    simp_rw [fH]
    exact integrable_finsetSum _ fun s _ => (hfh s).const_mul _
  have i2 : Integrable (fun x => H x ^ 2) (Q d) := by
    simp_rw [HH]
    exact integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun s' _ => (hhh s s').const_mul _
  have hA : (D.card : ℝ) * (1 / t) ≤ ∫ x, f x * H x ∂(Q d) := by
    simp_rw [fH]
    rw [integral_finsetSum _ fun s _ => (hfh s).const_mul _, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun s hs => ?_
    rw [integral_const_mul]
    change 1 / t ≤ σ s * δ s
    rw [hσδ]
    have := (Finset.mem_filter.1 hs).2
    rw [hδ] at this
    exact (not_le.1 this).le
  have hB : ∫ x, H x ^ 2 ∂(Q d) ≤ D.card * BB d := by
    simp_rw [HH]
    rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun s' _ => (hhh s s').const_mul _, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun s _ => ?_
    rw [integral_finsetSum _ fun s' _ => (hhh s s').const_mul _]
    calc ∑ s' ∈ D, ∫ x, σ s * σ s' * (h (sv s) x * h (sv s') x) ∂(Q d)
        ≤ ∑ s' ∈ D, ∫ x, h (sv s) x * h (sv s') x ∂(Q d) := by
          refine Finset.sum_le_sum fun s' _ => ?_
          rw [integral_const_mul]
          exact mul_le_of_le_one_left (corr_nonneg s s') (hσσ s s')
      _ ≤ ∑ s', ∫ x, h (sv s) x * h (sv s') x ∂(Q d) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun s' _ _ => corr_nonneg s s'
      _ ≤ BB d := corr_sum s
  set m : ℝ := (D.card : ℝ) * (1 / t) with hm
  have hm0 : 0 ≤ m := by positivity
  have hC : 2 * m * ∫ x, f x * H x ∂(Q d) ≤ m ^ 2 + ∫ x, H x ^ 2 ∂(Q d) := by
    have : ∫ x, 2 * m * (f x * H x) ∂(Q d) ≤ ∫ x, (m ^ 2 + H x ^ 2) ∂(Q d) := by
      refine integral_mono (i1.const_mul _) ((integrable_const _).add i2) fun x => ?_
      have h1 := h01 x
      have h2 : (f x * H x) ^ 2 ≤ H x ^ 2 := by
        rw [mul_pow]
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [h1.1, h1.2])
      change 2 * m * (f x * H x) ≤ m ^ 2 + H x ^ 2
      nlinarith [sq_nonneg (m - f x * H x)]
    rw [integral_const_mul, integral_add (integrable_const _) i2] at this
    simpa using this
  have hE : m ^ 2 ≤ D.card * BB d := by nlinarith
  rcases Nat.eq_zero_or_pos D.card with h0 | h0
  · rw [h0]
    have : 0 ≤ BB d := by unfold BB; positivity
    simp
    positivity
  · have h0' : (0 : ℝ) < D.card := by exact_mod_cast h0
    have h3 : m ^ 2 * t ^ 2 = (D.card : ℝ) ^ 2 := by rw [hm]; field_simp
    have h4 : (D.card : ℝ) * D.card ≤ D.card * (t ^ 2 * BB d) := by
      nlinarith [mul_le_mul_of_nonneg_right hE (sq_nonneg t)]
    exact le_of_mul_le_mul_left h4 h0'

/-- The oracle that always answers with the Gaussian mean. -/
noncomputable def OQ (d : ℕ) : Fin 2 → (E d → ℝ) → ℝ := fun _ f => ∫ x, f x ∂(Q d)

/-- The oracle for the pair (planted distribution, Gaussian) that hides the plant whenever the tolerance allows. -/
noncomputable def OP {d : ℕ} (t : ℝ) (s : Fin d → ℤˣ) : Fin 2 → (E d → ℝ) → ℝ := fun i f =>
  if i = 0 ∧ ¬ |∫ x, f x ∂(PP 1 (sv s)) - ∫ x, f x ∂(Q d)| ≤ 1 / t then ∫ x, f x ∂(PP 1 (sv s)) else ∫ x, f x ∂(Q d)

lemma tol_nonneg {t : ℝ} (ht : 0 < t) (y : ℝ) : 0 ≤ max (1 / t) y := le_max_of_le_left (by positivity)

lemma OQ_valid {d : ℕ} {t : ℝ} (ht : 0 < t) (i : Fin 2) : IsVSTAT t (Q d) (OQ d i) := by
  intro f _ _
  simp only [OQ, sub_self, abs_zero]
  exact tol_nonneg ht _

lemma OP_valid0 {d : ℕ} {t : ℝ} (ht : 0 < t) (s : Fin d → ℤˣ) : IsVSTAT t (PP 1 (sv s)) (OP t s 0) := by
  intro f _ _
  by_cases hc : |∫ x, f x ∂(PP 1 (sv s)) - ∫ x, f x ∂(Q d)| ≤ 1 / t
  · simp only [OP, hc, not_true_eq_false, and_false, if_false]
    rw [abs_sub_comm]
    exact le_max_of_le_left hc
  · simp only [OP, hc, not_false_eq_true, and_self, if_true, sub_self, abs_zero]
    exact tol_nonneg ht _

lemma OP_valid1 {d : ℕ} {t : ℝ} (ht : 0 < t) (s : Fin d → ℤˣ) : IsVSTAT t (Q d) (OP t s 1) := by
  intro f _ _
  simp only [OP, one_ne_zero, false_and, if_false, sub_self, abs_zero]
  exact tol_nonneg ht _

lemma bad_card {d : ℕ} {t : ℝ} (ht : 0 < t) : ∀ {q : ℕ} (T : SQAlg d q),
    ((Finset.univ.filter fun s : Fin d → ℤˣ => T.run (OP t s) ≠ T.run (OQ d)).card : ℝ) ≤ q * (t ^ 2 * BB d) := by
  have hB : 0 ≤ t ^ 2 * BB d := by unfold BB; positivity
  intro q T
  induction T with
  | output w =>
    simp only [SQAlg.run, ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty]
    push_cast
    exact mul_nonneg (Nat.cast_nonneg _) hB
  | @ask q i f hf h01 next ih =>
    have hsub : (Finset.univ.filter fun s : Fin d → ℤˣ =>
          (SQAlg.ask i f hf h01 next).run (OP t s) ≠ (SQAlg.ask i f hf h01 next).run (OQ d))
        ⊆ Dist t f ∪ (Finset.univ.filter fun s : Fin d → ℤˣ =>
          (next (∫ x, f x ∂(Q d))).run (OP t s) ≠ (next (∫ x, f x ∂(Q d))).run (OQ d)) := by
      intro s hs
      rw [Finset.mem_union]
      by_cases hc : |∫ x, f x ∂(PP 1 (sv s)) - ∫ x, f x ∂(Q d)| ≤ 1 / t
      · right
        have := (Finset.mem_filter.1 hs).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
        simpa only [SQAlg.run, OP, hc, not_true_eq_false, and_false, if_false, OQ] using this
      · left
        exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hc⟩
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h2 : ((Finset.univ.filter fun s : Fin d → ℤˣ =>
          (SQAlg.ask i f hf h01 next).run (OP t s) ≠ (SQAlg.ask i f hf h01 next).run (OQ d)).card : ℝ)
        ≤ (Dist t f).card + (Finset.univ.filter fun s : Fin d → ℤˣ =>
          (next (∫ x, f x ∂(Q d))).run (OP t s) ≠ (next (∫ x, f x ∂(Q d))).run (OQ d)).card := by
      exact_mod_cast h1
    have h3 := dist_card ht f hf h01
    have h4 := ih (∫ x, f x ∂(Q d))
    push_cast
    linarith

lemma wass_self {d : ℕ} {p : ℝ} (hp : 1 ≤ p) : wasserstein p (Q d) (Q d) = 0 := by
  have hm : Measurable (fun x : E d => (x, x)) := by fun_prop
  have e1 : ((Q d).map (fun x => (x, x))).map Prod.fst = Q d := by
    rw [Measure.map_map measurable_fst hm]; exact Measure.map_id
  have e2 : ((Q d).map (fun x => (x, x))).map Prod.snd = Q d := by
    rw [Measure.map_map measurable_snd hm]; exact Measure.map_id
  refine nonpos_iff_eq_zero.1 ((iInf₂_le ((Q d).map (fun x => (x, x))) ⟨e1, e2⟩).trans ?_)
  have h1 : (0 : ℝ) < p := by linarith
  have e3 : Measurable (fun z : E d × E d => ‖z.1 - z.2‖ₑ ^ p) := by fun_prop
  rw [lintegral_map e3 hm]
  simp [ENNReal.zero_rpow_of_pos h1, h1]

lemma wass_fin {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (w : E d) : wasserstein p (PP 1 w) (Q d) ≠ ∞ := by
  have := PP_prob zero_le_one le_rfl w
  have hp0 : 0 < p := by linarith
  have hQ : MemLp id (ENNReal.ofReal p) (Q d) := IsGaussian.memLp_id _ _ (by simp)
  have hP : MemLp id (ENNReal.ofReal p) (PP 1 w) :=
    (hQ.smul_measure (by simp : (2 : ℝ≥0∞) ≠ ∞)).mono_measure (PP_le zero_le_one le_rfl w)
  have hD : MemLp (fun z : E d × E d => z.1 - z.2) (ENNReal.ofReal p) ((PP 1 w).prod (Q d)) :=
    (hP.comp_fst (Q d)).sub (hQ.comp_snd (PP 1 w))
  have h1 := hD.2
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa using hp0) (by simp), ENNReal.toReal_ofReal hp0.le] at h1
  exact ne_top_of_le_ne_top h1.ne (iInf₂_le ((PP 1 w).prod (Q d)) ⟨by simp, by simp⟩)

lemma wass_lower {d : ℕ} {p : ℝ} (hp : 1 ≤ p) (μ ν : Measure (E d)) [IsProbabilityMeasure μ]
    (g : E d → ℝ) (hg : Measurable g) (h1 : Integrable g μ) (h2 : Integrable g ν)
    (hL : ∀ x y, |g x - g y| ≤ ‖x - y‖) :
    ENNReal.ofReal (∫ x, g x ∂μ - ∫ x, g x ∂ν) ≤ wasserstein p μ ν := by
  refine le_iInf₂ fun γ hγ => ?_
  obtain ⟨e1, e2⟩ := hγ
  have hγp : IsProbabilityMeasure γ := by
    constructor
    have : γ.map Prod.fst Set.univ = 1 := by rw [e1]; exact measure_univ
    rwa [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at this
  have i1 : Integrable (fun z : E d × E d => g z.1) γ := by
    rw [← e1] at h1; exact h1.comp_measurable measurable_fst
  have i2 : Integrable (fun z : E d × E d => g z.2) γ := by
    rw [← e2] at h2; exact h2.comp_measurable measurable_snd
  have e : ∫ x, g x ∂μ - ∫ x, g x ∂ν = ∫ z, (g z.1 - g z.2) ∂γ := by
    rw [integral_sub i1 i2, ← e1, ← e2, integral_map measurable_fst.aemeasurable hg.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable]
  rw [e]
  calc ENNReal.ofReal (∫ z, (g z.1 - g z.2) ∂γ) ≤ ‖∫ z, (g z.1 - g z.2) ∂γ‖ₑ := Real.ofReal_le_enorm _
    _ ≤ ∫⁻ z, ‖g z.1 - g z.2‖ₑ ∂γ := enorm_integral_le_lintegral_enorm _
    _ ≤ ∫⁻ z, ‖z.1 - z.2‖ₑ ∂γ := by
        refine lintegral_mono fun z => ?_
        rw [enorm_le_iff_norm_le]
        exact hL z.1 z.2
    _ ≤ (∫⁻ z, ‖z.1 - z.2‖ₑ ^ p ∂γ) ^ (1 / p) := by
        have := eLpNorm'_le_eLpNorm'_of_exponent_le (p := 1) (q := p) one_pos hp γ
          (f := fun z : E d × E d => z.1 - z.2) (by fun_prop)
        simpa [eLpNorm'] using this

lemma wass_sep {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : 1 ≤ p) (s : Fin d → ℤˣ) :
    (9 / 100) / √d ≤ (wasserstein p (PP 1 (sv s)) (Q d)).toReal := by
  have := PP_prob zero_le_one le_rfl (sv s)
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hn : ‖sv s‖ = √(d : ℝ) := by rw [← sv_norm s, Real.sqrt_sq (norm_nonneg _)]
  set g : E d → ℝ := fun x => Real.cos ⟪sv s, x⟫ / √d with hg
  have hgm : Measurable g := by fun_prop
  have i2 : Integrable g (Q d) := (gcos (sv s)).1.div_const _
  have i1 : Integrable g (PP 1 (sv s)) :=
    (i2.smul_measure (by simp : (2 : ℝ≥0∞) ≠ ∞)).mono_measure (PP_le zero_le_one le_rfl _)
  have hL : ∀ x y, |g x - g y| ≤ ‖x - y‖ := by
    intro x y
    simp only [hg]
    rw [← sub_div, abs_div, abs_of_pos hs, div_le_iff₀ hs]
    calc |Real.cos ⟪sv s, x⟫ - Real.cos ⟪sv s, y⟫| ≤ |⟪sv s, x⟫ - ⟪sv s, y⟫| := Real.abs_cos_sub_cos_le _ _
      _ = |⟪sv s, x - y⟫| := by rw [inner_sub_right]
      _ ≤ ‖sv s‖ * ‖x - y‖ := abs_real_inner_le_norm _ _
      _ = ‖x - y‖ * √d := by rw [hn, mul_comm]
  have h1 := wass_lower hp (PP 1 (sv s)) (Q d) g hgm i1 i2 hL
  rw [ENNReal.ofReal_le_iff_le_toReal (wass_fin hp _)] at h1
  refine le_trans ?_ h1
  have hhh : Integrable (fun x => h (sv s) x * h (sv s) x) (Q d) :=
    (h_int (sv s)).bdd_mul (c := 1) (h_meas _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_le]; exact h_bd _ x)
  have e : ∀ x, (1 + 1 * h (sv s) x) * g x = g x + (2 / √d * (h (sv s) x * h (sv s) x)
      + Real.exp (-‖sv s‖ ^ 2 / 2) / √d * h (sv s) x) := by
    intro x
    simp only [hg, h]
    ring
  have i3 : Integrable (fun x => 2 / √d * (h (sv s) x * h (sv s) x)
      + Real.exp (-‖sv s‖ ^ 2 / 2) / √d * h (sv s) x) (Q d) := (hhh.const_mul _).add ((h_int _).const_mul _)
  rw [intPP zero_le_one le_rfl]
  simp_rw [e]
  rw [integral_add i2 i3, integral_add (hhh.const_mul _) ((h_int _).const_mul _), integral_const_mul,
    integral_const_mul, h_zero, corr, real_inner_self_eq_norm_sq, sv_norm, Real.cosh_eq]
  have h2 : Real.exp (-(d : ℝ)) ≤ 2 / 5 := by
    have := Real.exp_neg_one_lt_d9
    have h3 : Real.exp (-(d : ℝ)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
    linarith
  have h3 : Real.exp (-(d : ℝ)) * Real.exp d = 1 := by rw [← Real.exp_add]; simp
  have h4 := Real.exp_pos (-(d : ℝ))
  have h5 : Real.exp (-(d : ℝ)) / 4 * ((Real.exp d + Real.exp (-(d : ℝ))) / 2 - 1)
      = (1 - Real.exp (-(d : ℝ))) ^ 2 / 8 := by
    linear_combination h3 / 8
  rw [h5]
  have h6 : (9 : ℝ) / 100 ≤ (1 - Real.exp (-(d : ℝ))) ^ 2 / 4 := by nlinarith
  calc (9 : ℝ) / 100 / √d ≤ (1 - Real.exp (-(d : ℝ))) ^ 2 / 4 / √d := by gcongr
    _ = _ := by ring

end OMA.S_arxiv_1909_07513_c2

open OMA.S_arxiv_1909_07513_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_07513_c2.main := by
  refine ⟨1 / 6, 1 / 25, by norm_num, by norm_num, ?_⟩
  intro d hd p hp _ q Ω _ P _ A hA
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs : 0 < √(d : ℝ) := Real.sqrt_pos.2 (by linarith)
  set t : ℝ := (2 : ℝ) ^ ((1 / 6 : ℝ) * d) with ht
  have ht0 : 0 < t := by positivity
  have hsv : ∀ s : Fin d → ℤˣ, sv s ≠ 0 := by
    intro s h0
    have := sv_norm s
    rw [h0, norm_zero] at this
    linarith
  have hQs : CentredSubgaussian 1 (Q d) := by
    have := PP_subg (κ := 0) le_rfl zero_le_one (0 : E d)
    rwa [PP_zero] at this
  have hQQ : Spiked 1 (Q d) (Q d) := by
    have := PP_spiked (κ := 0) le_rfl zero_le_one (sv (fun _ : Fin d => (1 : ℤˣ))) (hsv _)
    rwa [PP_zero] at this
  have h0 := hA (Q d) (Q d) hQQ hQs hQs (OQ d) (OQ_valid ht0 0) (OQ_valid ht0 1)
  have h1 := fun s : Fin d → ℤˣ => hA (PP 1 (sv s)) (Q d) (PP_spiked zero_le_one le_rfl _ (hsv s))
    (PP_subg zero_le_one le_rfl _) hQs (OP t s) (OP_valid0 ht0 s) (OP_valid1 ht0 s)
  rw [wass_self hp] at h0
  set F0 : Set Ω := {ω | 1 / 25 / √d < |(A ω).run (OQ d) - (0 : ℝ≥0∞).toReal|} with hF0
  set F : (Fin d → ℤˣ) → Set Ω := fun s =>
    {ω | 1 / 25 / √d < |(A ω).run (OP t s) - (wasserstein p (PP 1 (sv s)) (Q d)).toReal|} with hF
  set G : (Fin d → ℤˣ) → Set Ω := fun s => (toMeasurable P F0 ∪ toMeasurable P (F s))ᶜ with hG
  have hGm : ∀ s, MeasurableSet (G s) := fun s =>
    ((measurableSet_toMeasurable _ _).union (measurableSet_toMeasurable _ _)).compl
  have hGb : ∀ s, ∀ ω ∈ G s, (A ω).run (OP t s) ≠ (A ω).run (OQ d) := by
    intro s ω hω heq
    have n0 : ω ∉ F0 := fun h => hω (Or.inl (subset_toMeasurable _ _ h))
    have n1 : ω ∉ F s := fun h => hω (Or.inr (subset_toMeasurable _ _ h))
    simp only [hF0, hF, Set.mem_ofPred_eq, not_lt, ENNReal.toReal_zero, sub_zero] at n0 n1
    rw [heq] at n1
    have hw := wass_sep hd hp s
    have a0 := abs_le.1 n0
    have a1 := abs_le.1 n1
    have : (9 / 100 : ℝ) / √d ≤ (2 / 25) / √d := by
      have : (2 / 25 : ℝ) / √d = 1 / 25 / √d + 1 / 25 / √d := by ring
      linarith [a0.2, a1.1]
    rw [div_le_div_iff_of_pos_right hs] at this
    norm_num at this
  have hGP : ∀ s, (1 / 3 : ℝ) ≤ (P (G s)).toReal := by
    intro s
    have h2 : (P (G s)).toReal = 1 - (P (toMeasurable P F0 ∪ toMeasurable P (F s))).toReal := by
      have := prob_compl_eq_one_sub (μ := P)
        ((measurableSet_toMeasurable P F0).union (measurableSet_toMeasurable P (F s)))
      rw [hG]
      simp only
      rw [this, ENNReal.toReal_sub_of_le prob_le_one (by simp)]
      simp
    have h3 : P (toMeasurable P F0 ∪ toMeasurable P (F s)) ≤ 1 / 3 + 1 / 3 := by
      refine (measure_union_le _ _).trans ?_
      rw [measure_toMeasurable, measure_toMeasurable]
      exact add_le_add h0 (h1 s)
    have h4 : (P (toMeasurable P F0 ∪ toMeasurable P (F s))).toReal ≤ 2 / 3 := by
      have e : (1 / 3 + 1 / 3 : ℝ≥0∞).toReal = 2 / 3 := by
        rw [ENNReal.toReal_add (by simp) (by simp)]
        norm_num
      rw [← e]
      exact ENNReal.toReal_mono (by simp) h3
    linarith
  have hsum : ∑ s, (P (G s)).toReal ≤ q * (t ^ 2 * BB d) := by
    have e1 : ∀ s, (P (G s)).toReal = ∫ ω, (G s).indicator (fun _ => (1 : ℝ)) ω ∂P := by
      intro s
      rw [integral_indicator_const _ (hGm s)]
      simp [Measure.real]
    simp_rw [e1]
    have i1 : ∀ s, Integrable ((G s).indicator (fun _ => (1 : ℝ))) P := fun s =>
      (integrable_const _).indicator (hGm s)
    rw [← integral_finsetSum _ fun s _ => i1 s]
    have : ∫ ω, ∑ s, (G s).indicator (fun _ => (1 : ℝ)) ω ∂P ≤ ∫ _ω, (q * (t ^ 2 * BB d) : ℝ) ∂P := by
      refine integral_mono (integrable_finsetSum _ fun s _ => i1 s) (integrable_const _) fun ω => ?_
      refine le_trans ?_ (bad_card ht0 (A ω))
      rw [Finset.card_filter]
      push_cast
      refine Finset.sum_le_sum fun s _ => ?_
      by_cases hω : ω ∈ G s
      · simp [hω, hGb s ω hω]
      · simp only [hω, not_false_eq_true, Set.indicator_of_notMem]
        split_ifs <;> norm_num
    simpa using this
  have hcard : (2 : ℝ) ^ d * (1 / 3) ≤ ∑ s, (P (G s)).toReal := by
    have := Finset.card_nsmul_le_sum (Finset.univ : Finset (Fin d → ℤˣ)) (fun s => (P (G s)).toReal) (1 / 3)
      (fun s _ => hGP s)
    simpa using this
  have h5 : t ^ 3 ≤ Real.exp (d / 2) := by
    have e1 : t ^ 3 = (2 : ℝ) ^ ((d : ℝ) / 2) := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    have e2 : Real.exp (d / 2) = Real.exp 1 ^ ((d : ℝ) / 2) := by rw [← Real.exp_mul, one_mul]
    rw [e1, e2]
    exact Real.rpow_le_rpow (by norm_num) (by linarith [Real.exp_one_gt_d9]) (by positivity)
  have h6 : Real.exp (-(d : ℝ) / 2) * Real.exp (d / 2) = 1 := by
    rw [← Real.exp_add]; ring_nf; simp
  have h7 : (2 : ℝ) ^ d * (1 / 3) ≤ q * (t ^ 2 * BB d) := hcard.trans hsum
  have h8 : (4 / 3 : ℝ) ≤ q * t ^ 2 * Real.exp (-(d : ℝ) / 2) := by
    have h2d : (0 : ℝ) < 2 ^ d := by positivity
    have : (2 : ℝ) ^ d * (4 / 3) ≤ 2 ^ d * (q * t ^ 2 * Real.exp (-(d : ℝ) / 2)) := by
      unfold BB at h7
      linarith
    exact le_of_mul_le_mul_left this h2d
  have h9 : Real.exp (d / 2) ≤ q * t ^ 2 := by
    have h10 := mul_le_mul_of_nonneg_right h8 (Real.exp_pos ((d : ℝ) / 2)).le
    have h11 : q * t ^ 2 * Real.exp (-(d : ℝ) / 2) * Real.exp (d / 2) = q * t ^ 2 := by
      rw [mul_assoc, h6, mul_one]
    rw [h11] at h10
    have := Real.exp_pos ((d : ℝ) / 2)
    linarith
  have h12 : t ^ 2 * t ≤ t ^ 2 * q := by nlinarith
  exact le_of_mul_le_mul_left h12 (by positivity)
