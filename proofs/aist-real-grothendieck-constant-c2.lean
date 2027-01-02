import OMAStatements.S_aist_real_grothendieck_constant_c2
import Mathlib

/-!
Proof of aist-real-grothendieck-constant-c2. Source of the statement: S. Heilman, C. Jones, G. Malavolta,
Primal/Dual Method for the Grothendieck Constant, https://arxiv.org/abs/2610.10477, Theorem 2.2.

Outline. (1) For `f` in `L^2` of Gaussian measure, `E f(X) f(Y) = ∑ c_m t^m` with `c_m ≥ 0`: this is explicit for
combinations of exponentials (tensor powers), and passes to the limit since these are dense. (2) Upper bound on a scheme:
Krivine rounding of unit vectors together with tensor powers of the vectors (Lemma 2.1 of the paper). (3) Near-optimal
schemes: discretize `x / ‖x‖` on `ℝ^N` by finitely many unit vectors `U(x)`; finite duality gives random signs with
`E x_i y_j = ⟨w_i, w_j⟩ / K_G`; composed with `U` they form a scheme whose coefficients are nonnegative, have sum
`1 / K_G`, and concentrate on `m = 1` as `N → ∞` (in the spirit of Naor and Regev). (4) The multiplier `q` attaining the
minimum comes from separating an open convex set from the convex class of admissible sequences in `ℓ^1`.
-/

open MeasureTheory ProbabilityTheory OMA.S_aist_real_grothendieck_constant_c2
open scoped ENNReal NNReal

namespace OMA.GrothendieckDuality


abbrev EE (n : ℕ) := EuclideanSpace ℝ (Fin n)
noncomputable abbrev gam (n : ℕ) : Measure (EE n) := stdGaussian (EE n)
noncomputable def mix (n : ℕ) (t : ℝ) (p : EE n × EE n) : EE n := t • p.1 + √(1 - t ^ 2) • p.2

lemma continuous_mix (n : ℕ) (t : ℝ) : Continuous (mix n t) := by
  unfold mix; fun_prop

lemma charFun_gam (n : ℕ) (b : EE n) :
    ∫ x, Complex.exp (((inner ℝ x b : ℝ) : ℂ) * Complex.I) ∂(gam n) = Complex.exp (((-‖b‖ ^ 2 / 2 : ℝ)) : ℂ) := by
  rw [← charFun_apply, charFun_stdGaussian]
  push_cast; rfl

lemma charFun_prod_gam (n : ℕ) (a b : EE n) :
    ∫ p : EE n × EE n, Complex.exp (((inner ℝ p.1 a + inner ℝ p.2 b : ℝ) : ℂ) * Complex.I) ∂((gam n).prod (gam n))
      = Complex.exp (((-(‖a‖ ^ 2 + ‖b‖ ^ 2) / 2 : ℝ)) : ℂ) := by
  have h : ∀ p : EE n × EE n, Complex.exp (((inner ℝ p.1 a + inner ℝ p.2 b : ℝ) : ℂ) * Complex.I)
      = Complex.exp (((inner ℝ p.1 a : ℝ) : ℂ) * Complex.I) * Complex.exp (((inner ℝ p.2 b : ℝ) : ℂ) * Complex.I) := by
    intro p
    rw [← Complex.exp_add]; push_cast; ring_nf
  simp_rw [h]
  rw [integral_prod_mul (fun x : EE n => Complex.exp (((inner ℝ x a : ℝ) : ℂ) * Complex.I))
    (fun x : EE n => Complex.exp (((inner ℝ x b : ℝ) : ℂ) * Complex.I)), charFun_gam, charFun_gam, ← Complex.exp_add]
  congr 1; push_cast; ring

lemma one_sub_sq_nonneg {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) : 0 ≤ 1 - t ^ 2 := by
  nlinarith [ht.1, ht.2]

lemma mix_mp {n : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    MeasurePreserving (mix n t) ((gam n).prod (gam n)) (gam n) := by
  refine ⟨(continuous_mix n t).measurable, ?_⟩
  have : IsProbabilityMeasure (((gam n).prod (gam n)).map (mix n t)) :=
    Measure.isProbabilityMeasure_map (continuous_mix n t).measurable.aemeasurable
  apply Measure.ext_of_charFun
  ext b
  rw [charFun_apply, integral_map (continuous_mix n t).measurable.aemeasurable (by fun_prop), charFun_apply,
    charFun_gam]
  have h : ∀ p : EE n × EE n, (inner ℝ (mix n t p) b : ℝ) = inner ℝ p.1 (t • b) + inner ℝ p.2 (√(1 - t ^ 2) • b) := by
    intro p
    simp only [mix, inner_add_left, inner_smul_left, inner_smul_right]; simp
  simp_rw [h]
  rw [charFun_prod_gam]
  congr 3
  rw [norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    Real.sq_sqrt (one_sub_sq_nonneg ht)]
  ring

lemma law_joint {n d : ℕ} (u v : EE d) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    (Measure.pi (fun _ : Fin d => gam n)).map (fun G => (∑ k, u k • G k, ∑ k, v k • G k)) =
      ((gam n).prod (gam n)).map (fun p => (p.1, mix n (inner ℝ u v) p)) := by
  have ht : (inner ℝ u v : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
    have := abs_real_inner_le_norm u v
    rw [hu, hv, one_mul] at this
    exact abs_le.mp this
  have hm1 : Measurable (fun G : Fin d → EE n => (∑ k, u k • G k, ∑ k, v k • G k)) := by fun_prop
  have hm2 : Measurable (fun p : EE n × EE n => (p.1, mix n (inner ℝ u v) p)) := by
    have := (continuous_mix n (inner ℝ u v)).measurable
    fun_prop
  have : IsProbabilityMeasure ((Measure.pi (fun _ : Fin d => gam n)).map (fun G => (∑ k, u k • G k, ∑ k, v k • G k))) :=
    Measure.isProbabilityMeasure_map hm1.aemeasurable
  have : IsProbabilityMeasure (((gam n).prod (gam n)).map (fun p => (p.1, mix n (inner ℝ u v) p))) :=
    Measure.isProbabilityMeasure_map hm2.aemeasurable
  apply Measure.ext_of_charFunDual
  ext L
  obtain ⟨a, ha⟩ : ∃ a : EE n, ∀ x, L (x, 0) = inner ℝ x a := by
    refine ⟨(InnerProductSpace.toDual ℝ (EE n)).symm (L.comp (ContinuousLinearMap.inl ℝ (EE n) (EE n))), fun x => ?_⟩
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]; rfl
  obtain ⟨b, hb⟩ : ∃ b : EE n, ∀ x, L (0, x) = inner ℝ x b := by
    refine ⟨(InnerProductSpace.toDual ℝ (EE n)).symm (L.comp (ContinuousLinearMap.inr ℝ (EE n) (EE n))), fun x => ?_⟩
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]; rfl
  have hL : ∀ x y, L (x, y) = inner ℝ x a + inner ℝ y b := by
    intro x y
    rw [← ha, ← hb, ← map_add]; simp
  rw [charFunDual_apply, charFunDual_apply, integral_map hm1.aemeasurable (by fun_prop),
    integral_map hm2.aemeasurable (by fun_prop)]
  simp_rw [hL]
  have h1 : ∀ G : Fin d → EE n, Complex.exp (((inner ℝ (∑ k, u k • G k) a + inner ℝ (∑ k, v k • G k) b : ℝ) : ℂ) * Complex.I)
      = ∏ k, Complex.exp (((inner ℝ (G k) (u k • a + v k • b) : ℝ) : ℂ) * Complex.I) := by
    intro G
    rw [← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum]
    congr 3
    rw [sum_inner, sum_inner, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [inner_add_right, inner_smul_left, inner_smul_right]
  have h2 : ∀ p : EE n × EE n, (inner ℝ p.1 a + inner ℝ (mix n (inner ℝ u v) p) b : ℝ)
      = inner ℝ p.1 (a + (inner ℝ u v : ℝ) • b) + inner ℝ p.2 (√(1 - (inner ℝ u v : ℝ) ^ 2) • b) := by
    intro p
    simp only [mix, inner_add_left, inner_smul_left, inner_smul_right, inner_add_right]; simp; ring
  simp_rw [h1, h2]
  rw [charFun_prod_gam, integral_fintype_prod_eq_prod (fun k (x : EE n) => Complex.exp (((inner ℝ x (u k • a + v k • b) : ℝ) : ℂ) * Complex.I))]
  simp_rw [charFun_gam]
  rw [← Complex.exp_sum, ← Complex.ofReal_sum]
  congr 2
  have hu2 : ∑ k, (u k) ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hu]; norm_num
  have hv2 : ∑ k, (v k) ^ 2 = 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hv]; norm_num
  have huv : ∑ k, u k * v k = inner ℝ u v := by
    simp [PiLp.inner_apply, mul_comm]
  have e1 : ∀ k, -‖u k • a + v k • b‖ ^ 2 / 2 = -(u k ^ 2 * ‖a‖ ^ 2 + 2 * (u k * v k) * inner ℝ a b + v k ^ 2 * ‖b‖ ^ 2) / 2 := by
    intro k
    rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    simp [inner_smul_left, inner_smul_right]; ring
  simp_rw [e1]
  rw [← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum, hu2, hv2, huv]
  rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    Real.sq_sqrt (one_sub_sq_nonneg ht)]
  simp [inner_smul_right]; ring

lemma map_inner_gam {n : ℕ} (a : EE n) :
    (gam n).map (fun x => (inner ℝ a x : ℝ)) = gaussianReal 0 (‖a‖ ^ 2).toNNReal := by
  have h := IsGaussian.map_eq_gaussianReal (μ := gam n) (innerSL ℝ a)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm] at h
  exact h

lemma integrable_exp_inner {n : ℕ} (a : EE n) (s : ℝ) :
    Integrable (fun x => Real.exp (s * inner ℝ a x)) (gam n) := by
  have h := integrable_exp_mul_gaussianReal (μ := 0) (v := (‖a‖ ^ 2).toNNReal) s
  rw [← map_inner_gam] at h
  exact h.comp_measurable (by fun_prop)

lemma integral_exp_inner {n : ℕ} (a : EE n) :
    ∫ x, Real.exp (inner ℝ a x) ∂(gam n) = Real.exp (‖a‖ ^ 2 / 2) := by
  have h := mgf_gaussianReal (map_inner_gam a) 1
  simp only [mgf, one_mul] at h
  rw [h]
  congr 1
  rw [Real.coe_toNNReal _ (by positivity)]; ring

noncomputable def ex {n : ℕ} (a : EE n) (x : EE n) : ℝ := Real.exp (inner ℝ a x - ‖a‖ ^ 2 / 2)

lemma continuous_ex {n : ℕ} (a : EE n) : Continuous (ex a) := by unfold ex; fun_prop

lemma memLp_ex {n : ℕ} (a : EE n) : MemLp (ex a) 2 (gam n) := by
  rw [memLp_two_iff_integrable_sq (continuous_ex a).aestronglyMeasurable]
  have := (integrable_exp_inner a 2).const_mul (Real.exp (- ‖a‖ ^ 2))
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  simp only [ex, ← Real.exp_add, ← Real.exp_nat_mul]
  congr 1; push_cast; ring

lemma kernel_ex {n : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (a b : EE n) :
    ∫ p, ex a p.1 * ex b (mix n t p) ∂((gam n).prod (gam n)) = Real.exp (t * inner ℝ a b) := by
  have h : ∀ p : EE n × EE n, ex a p.1 * ex b (mix n t p)
      = (Real.exp (-(‖a‖ ^ 2 + ‖b‖ ^ 2) / 2) * Real.exp (inner ℝ (a + t • b) p.1)) * Real.exp (inner ℝ (√(1 - t ^ 2) • b) p.2) := by
    intro p
    simp only [ex, mix, ← Real.exp_add]
    congr 1
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]; simp; ring
  simp_rw [h]
  rw [integral_prod_mul (fun x : EE n => Real.exp (-(‖a‖ ^ 2 + ‖b‖ ^ 2) / 2) * Real.exp (inner ℝ (a + t • b) x))
    (fun x : EE n => Real.exp (inner ℝ (√(1 - t ^ 2) • b) x)), integral_const_mul, integral_exp_inner, integral_exp_inner,
    ← Real.exp_add, ← Real.exp_add]
  congr 1
  rw [norm_add_sq_real, norm_smul, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs,
    Real.sq_sqrt (one_sub_sq_nonneg ht)]
  simp [inner_smul_right]; ring

lemma memLp_lin {n : ℕ} (w : EE n) : MemLp (fun x => (inner ℝ w x : ℝ)) 2 (gam n) :=
  IsGaussian.memLp_dual (gam n) (innerSL ℝ w) 2 (by norm_num)

lemma integral_lin_ex {n : ℕ} (w a : EE n) :
    ∫ x, inner ℝ w x * ex a x ∂(gam n) = inner ℝ w a := by
  set I := ∫ x, inner ℝ w x * ex a x ∂(gam n) with hI
  have hi1 : Integrable (ex a) (gam n) := (memLp_ex a).integrable (by norm_num)
  have hi2 : Integrable (fun x => inner ℝ w x * ex a x) (gam n) := (memLp_lin w).integrable_mul (memLp_ex a)
  have hone : ∫ x, ex a x ∂(gam n) = 1 := by
    have : ∀ x, ex a x = Real.exp (-(‖a‖ ^ 2 / 2)) * Real.exp (inner ℝ a x) := by
      intro x; rw [ex, ← Real.exp_add]; congr 1; ring
    simp_rw [this]
    rw [integral_const_mul, integral_exp_inner, ← Real.exp_add]; simp
  have hs : ∀ s : ℝ, 1 + s * I ≤ Real.exp (s * inner ℝ w a + s ^ 2 * (‖w‖ ^ 2 / 2)) := by
    intro s
    have e1 : ∀ x, Real.exp (s * inner ℝ w x) * ex a x = Real.exp (-(‖a‖ ^ 2 / 2)) * Real.exp (1 * inner ℝ (a + s • w) x) := by
      intro x; rw [ex, ← Real.exp_add, ← Real.exp_add]; congr 1
      simp [inner_add_left, inner_smul_left]; ring
    have e2 : ∫ x, Real.exp (s * inner ℝ w x) * ex a x ∂(gam n) = Real.exp (s * inner ℝ w a + s ^ 2 * (‖w‖ ^ 2 / 2)) := by
      simp_rw [e1, one_mul]
      rw [integral_const_mul, integral_exp_inner, ← Real.exp_add]
      congr 1
      rw [norm_add_sq_real, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inner_smul_right, real_inner_comm]; ring
    have e3 : 1 + s * I = ∫ x, (1 + s * inner ℝ w x) * ex a x ∂(gam n) := by
      have : ∀ x, (1 + s * inner ℝ w x) * ex a x = ex a x + s * (inner ℝ w x * ex a x) := by intro x; ring
      simp_rw [this]
      rw [integral_add hi1 (hi2.const_mul s), integral_const_mul, hone]
    rw [e3, ← e2]
    refine integral_mono ?_ ?_ fun x => ?_
    · have : (fun x => (1 + s * inner ℝ w x) * ex a x) = fun x => ex a x + s * (inner ℝ w x * ex a x) := by
        ext x; ring
      rw [this]; exact hi1.add (hi2.const_mul s)
    · simp_rw [e1]; exact (integrable_exp_inner _ 1).const_mul _
    · have h1 := Real.add_one_le_exp (s * (inner ℝ w x : ℝ))
      have h2 : 0 ≤ ex a x := (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_right (by linarith) h2
  have hmin : IsLocalMin (fun s : ℝ => Real.exp (s * inner ℝ w a + s ^ 2 * (‖w‖ ^ 2 / 2)) - 1 - s * I) 0 := by
    refine Filter.Eventually.of_forall fun s => ?_
    have := hs s
    simp; linarith
  have hd : HasDerivAt (fun s : ℝ => Real.exp (s * inner ℝ w a + s ^ 2 * (‖w‖ ^ 2 / 2)) - 1 - s * I)
      (Real.exp (0 * inner ℝ w a + 0 ^ 2 * (‖w‖ ^ 2 / 2)) * (1 * inner ℝ w a + (2 * 0 ^ (2-1) * 1) * (‖w‖ ^ 2 / 2)) - 1 * I) 0 := by
    have h1 := (hasDerivAt_id (0 : ℝ)).mul_const (inner ℝ w a : ℝ)
    have h2 := ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (‖w‖ ^ 2 / 2)
    have h3 := ((h1.add h2).exp.sub_const 1).sub ((hasDerivAt_id (0 : ℝ)).mul_const I)
    convert! h3 using 1
  have := hmin.hasDerivAt_eq_zero hd
  simp at this
  linarith

noncomputable def eL {n : ℕ} (a : EE n) : Lp ℝ 2 (gam n) := (memLp_ex a).toLp _
noncomputable def linL {n : ℕ} (w : EE n) : Lp ℝ 2 (gam n) := (memLp_lin w).toLp _
noncomputable def S1 (n : ℕ) : Lp ℝ 2 (gam n) →ₗᵢ[ℝ] Lp ℝ 2 ((gam n).prod (gam n)) :=
  Lp.compMeasurePreservingₗᵢ ℝ Prod.fst measurePreserving_fst
noncomputable def S2 (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    Lp ℝ 2 (gam n) →ₗᵢ[ℝ] Lp ℝ 2 ((gam n).prod (gam n)) :=
  Lp.compMeasurePreservingₗᵢ ℝ (mix n t) (mix_mp ht)

lemma inner_S {n : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) {f g : EE n → ℝ} (hf : MemLp f 2 (gam n))
    (hg : MemLp g 2 (gam n)) :
    inner ℝ (S1 n (hf.toLp f)) (S2 n ht (hg.toLp g)) = ∫ p, f p.1 * g (mix n t p) ∂((gam n).prod (gam n)) := by
  have h1 : S1 n (hf.toLp f) = (hf.comp_measurePreserving measurePreserving_fst).toLp _ := rfl
  have h2 : S2 n ht (hg.toLp g) = (hg.comp_measurePreserving (mix_mp ht)).toLp _ := rfl
  rw [h1, h2, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [(hf.comp_measurePreserving (measurePreserving_fst (μ := gam n) (ν := gam n))).coeFn_toLp,
    (hg.comp_measurePreserving (mix_mp ht)).coeFn_toLp] with p h3 h4
  rw [h3, h4]
  simp [mul_comm]

lemma inner_L {n : ℕ} {f g : EE n → ℝ} (hf : MemLp f 2 (gam n)) (hg : MemLp g 2 (gam n)) :
    inner ℝ (hf.toLp f) (hg.toLp g) = ∫ x, f x * g x ∂(gam n) := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with p h3 h4
  rw [h3, h4]
  simp [mul_comm]

/-- Density of the span of the exponentials. -/
lemma dense_eL (n : ℕ) : (Submodule.span ℝ (Set.range (eL (n := n)))).topologicalClosure = ⊤ := by
  rw [Submodule.topologicalClosure_eq_top_iff, Submodule.eq_bot_iff]
  intro g hg
  have hgm : MemLp g 2 (gam n) := Lp.memLp g
  have hgi : Integrable g (gam n) := hgm.integrable (by norm_num)
  have h0 : ∀ a : EE n, ∫ x, g x * Real.exp (inner ℝ a x) ∂(gam n) = 0 := by
    intro a
    have h1 := (Submodule.mem_orthogonal _ _).1 hg (eL a) (Submodule.subset_span ⟨a, rfl⟩)
    have h2 : g = hgm.toLp g := (Lp.toLp_coeFn g hgm).symm
    rw [h2, eL, inner_L] at h1
    have : ∀ x, ex a x * g x = Real.exp (-(‖a‖ ^ 2 / 2)) * (g x * Real.exp (inner ℝ a x)) := by
      intro x
      rw [ex, sub_eq_add_neg, Real.exp_add]; ring
    simp_rw [this] at h1
    rw [integral_const_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left (Real.exp_pos _).ne'
  have hgsm : AEStronglyMeasurable g (gam n) := hgm.1
  have hgme : Measurable g := (Lp.stronglyMeasurable g).measurable
  set gp : EE n → ℝ≥0 := fun x => (g x).toNNReal with hgp
  set gn : EE n → ℝ≥0 := fun x => (-g x).toNNReal with hgn
  have mgp : Measurable gp := hgme.real_toNNReal
  have mgn : Measurable gn := hgme.neg.real_toNNReal
  set mp := (gam n).withDensity (fun x => (gp x : ℝ≥0∞)) with hmp
  set mn := (gam n).withDensity (fun x => (gn x : ℝ≥0∞)) with hmn
  have fp : IsFiniteMeasure mp := by
    refine isFiniteMeasure_withDensity_ofReal (f := g) hgi.2
  have fn : IsFiniteMeasure mn := by
    refine isFiniteMeasure_withDensity_ofReal (f := fun x => -g x) hgi.neg.2
  have hsub : ∀ x, (gp x : ℝ) - (gn x : ℝ) = g x := by
    intro x
    simp only [hgp, hgn, Real.coe_toNNReal']
    exact max_zero_sub_max_neg_zero_eq_self (g x)
  have hexp : ∀ (a : EE n) (s : ℝ), MemLp (fun x => Real.exp (s * inner ℝ a x)) 2 (gam n) := by
    intro a s
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    refine (integrable_exp_inner a (2 * s)).congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have igp : ∀ (a : EE n) (s : ℝ), Integrable (fun x => (gp x : ℝ) * Real.exp (s * inner ℝ a x)) (gam n) := by
    intro a s
    have : MemLp (fun x => (gp x : ℝ)) 2 (gam n) := hgm.mono (by fun_prop) (Filter.Eventually.of_forall fun x => by
      simp only [hgp, Real.coe_toNNReal', Real.norm_eq_abs]
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (le_abs_self _) (abs_nonneg _))
    exact this.integrable_mul (hexp a s)
  have ign : ∀ (a : EE n) (s : ℝ), Integrable (fun x => (gn x : ℝ) * Real.exp (s * inner ℝ a x)) (gam n) := by
    intro a s
    have : MemLp (fun x => (gn x : ℝ)) 2 (gam n) := hgm.mono (by fun_prop) (Filter.Eventually.of_forall fun x => by
      simp only [hgn, Real.coe_toNNReal', Real.norm_eq_abs]
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (neg_le_abs _) (abs_nonneg _))
    exact this.integrable_mul (hexp a s)
  have hmgf : ∀ a : EE n, mgf (fun x => (inner ℝ a x : ℝ)) mp = mgf (fun x => (inner ℝ a x : ℝ)) mn := by
    intro a
    ext s
    rw [mgf, mgf, hmp, hmn, integral_withDensity_eq_integral_smul mgp, integral_withDensity_eq_integral_smul mgn]
    rw [← sub_eq_zero]
    simp only [NNReal.smul_def, smul_eq_mul]
    rw [← integral_sub (igp a s) (ign a s)]
    have := h0 (s • a)
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [← sub_mul, hsub, inner_smul_left]; simp
  have hset : ∀ a : EE n, integrableExpSet (fun x => (inner ℝ a x : ℝ)) mp = Set.univ := by
    intro a
    ext s
    simp only [integrableExpSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    rw [hmp, integrable_withDensity_iff_integrable_smul mgp]
    simpa only [NNReal.smul_def, smul_eq_mul] using igp a s
  have hzero : mp = 0 ↔ mn = 0 := by
    have h1 := congrFun (hmgf 0) 0
    simp [mgf] at h1
    have h2 : mp Set.univ = mn Set.univ :=
      (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).1 h1
    rw [← Measure.measure_univ_eq_zero, ← Measure.measure_univ_eq_zero, h2]
  have heq : mp = mn := by
    apply Measure.ext_of_charFun
    ext a
    have h1 := eqOn_complexMGF_of_mgf' (hmgf a) hzero
    have h2 := h1 (show Complex.I ∈ _ by simp [hset a])
    simp only [complexMGF] at h2
    rw [charFun_apply, charFun_apply]
    convert h2 using 4 with x x
    · rw [real_inner_comm, mul_comm]
    · rw [real_inner_comm, mul_comm]
  have hae : (g : EE n → ℝ) =ᵐ[gam n] 0 := by
    refine hgi.ae_eq_zero_of_forall_setIntegral_eq_zero fun s hs _ => ?_
    have h1 : mp s = mn s := by rw [heq]
    rw [hmp, hmn, withDensity_apply _ hs, withDensity_apply _ hs] at h1
    have h2 := integral_eq_lintegral_pos_part_sub_lintegral_neg_part (hgi.integrableOn (s := s))
    rw [h2]
    have h3 : ∫⁻ x in s, ENNReal.ofReal (g x) ∂(gam n) = ∫⁻ x in s, ENNReal.ofReal (-g x) ∂(gam n) := h1
    rw [h3, sub_self]
  rw [Lp.eq_zero_iff_ae_eq_zero]
  exact hae

abbrev Tn (n m : ℕ) := EuclideanSpace ℝ (Fin m → Fin n)
noncomputable abbrev Fk (n : ℕ) := lp (fun m : ℕ => Tn n m) 2

noncomputable def tens {n : ℕ} (m : ℕ) (a : EE n) : Tn n m := WithLp.toLp 2 (fun i => ∏ j, a (i j))

lemma inner_tens {n : ℕ} (m : ℕ) (a b : EE n) : inner ℝ (tens m a) (tens m b) = (inner ℝ a b : ℝ) ^ m := by
  simp only [tens, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ) (fun _ i => b i * a i)]
  simp

noncomputable def VV {n : ℕ} (m : ℕ) : (EE n →₀ ℝ) →ₗ[ℝ] Tn n m :=
  Finsupp.linearCombination ℝ (fun a => (√(m.factorial : ℝ))⁻¹ • tens m a)
noncomputable def FF {n : ℕ} : (EE n →₀ ℝ) →ₗ[ℝ] Lp ℝ 2 (gam n) := Finsupp.linearCombination ℝ eL

lemma inner_VV {n : ℕ} (m : ℕ) (α : EE n →₀ ℝ) :
    ‖VV m α‖ ^ 2 = ∑ a ∈ α.support, ∑ b ∈ α.support, α a * α b * ((inner ℝ a b : ℝ) ^ m / m.factorial) := by
  rw [← real_inner_self_eq_norm_sq, VV, Finsupp.linearCombination_apply, Finsupp.sum, sum_inner]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right, inner_tens]
  have : (√(m.factorial : ℝ))⁻¹ * (√(m.factorial : ℝ))⁻¹ = (m.factorial : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by positivity)]
  simp only [conj_trivial]
  rw [div_eq_mul_inv, ← this]; ring

lemma hasSum_VV {n : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) (α : EE n →₀ ℝ) :
    HasSum (fun m => ‖VV m α‖ ^ 2 * t ^ m) (inner ℝ (S1 n (FF α)) (S2 n ht (FF α))) := by
  have h1 : (inner ℝ (S1 n (FF α)) (S2 n ht (FF α)) : ℝ)
      = ∑ a ∈ α.support, ∑ b ∈ α.support, α a * α b * Real.exp (t * inner ℝ a b) := by
    rw [FF, Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_sum, sum_inner]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right, eL, eL, inner_S, kernel_ex ht]
    simp only [conj_trivial]; ring
  rw [h1]
  simp_rw [inner_VV, Finset.sum_mul]
  refine hasSum_sum fun a _ => hasSum_sum fun b _ => ?_
  have h2 := (NormedSpace.expSeries_div_hasSum_exp (t * inner ℝ a b : ℝ)).mul_left (α a * α b)
  rw [← Real.exp_eq_exp_ℝ] at h2
  have h3 : (fun m : ℕ => α a * α b * ((inner ℝ a b : ℝ) ^ m / m.factorial) * t ^ m)
      = fun m : ℕ => α a * α b * ((t * inner ℝ a b) ^ m / m.factorial) := by
    funext m; rw [mul_pow]; ring
  rw [h3]; exact h2

lemma one_mem_Icc' : (1 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by constructor <;> norm_num

lemma mix_one (n : ℕ) : mix n 1 = Prod.fst := by
  ext p; simp [mix]

lemma S2_one (n : ℕ) : S2 n one_mem_Icc' = S1 n := by
  unfold S1 S2
  congr 1
  exact mix_one n

lemma hasSum_VV_one {n : ℕ} (α : EE n →₀ ℝ) : HasSum (fun m => ‖VV m α‖ ^ 2) (‖FF α‖ ^ 2) := by
  have h := hasSum_VV one_mem_Icc' α
  rw [S2_one, LinearIsometry.inner_map_map, real_inner_self_eq_norm_sq] at h
  simpa using h

noncomputable def WW {n : ℕ} (α : EE n →₀ ℝ) : Fk n :=
  ⟨fun m => VV m α, memℓp_gen (by simpa using (hasSum_VV_one α).summable)⟩

lemma norm_WW {n : ℕ} (α : EE n →₀ ℝ) : ‖WW α‖ = ‖FF α‖ := by
  have h1 : ‖WW α‖ ^ 2 = ‖FF α‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, lp.inner_eq_tsum, ← (hasSum_VV_one α).tsum_eq]
    refine tsum_congr fun m => ?_
    exact real_inner_self_eq_norm_sq _
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h1

lemma WW_sub {n : ℕ} (α β : EE n →₀ ℝ) : WW α - WW β = WW (α - β) := by
  ext1; funext m
  exact (map_sub (VV m) α β).symm

lemma summable_Fk {n : ℕ} (φ : Fk n) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    Summable (fun m => ‖φ m‖ ^ 2 * t ^ m) := by
  have h := lp.summable_inner (𝕜 := ℝ) φ φ
  simp_rw [real_inner_self_eq_norm_sq] at h
  refine h.of_norm_bounded fun m => ?_
  rw [norm_mul, norm_pow, norm_pow, norm_norm, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (abs_le.2 ht))

lemma tsum_Fk_sub {n : ℕ} (φ ψ : Fk n) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    |∑' m, ‖φ m‖ ^ 2 * t ^ m - ∑' m, ‖ψ m‖ ^ 2 * t ^ m| ≤ ‖φ - ψ‖ * ‖φ + ψ‖ := by
  rw [← (summable_Fk φ ht).tsum_sub (summable_Fk ψ ht)]
  have hh := lp.tsum_mul_le_mul_norm (p := 2) (q := 2) (by simpa using Real.HolderConjugate.two_two) (φ - ψ) (φ + ψ)
  refine le_trans ?_ hh.2
  rw [← Real.norm_eq_abs]
  refine tsum_of_norm_bounded hh.1.hasSum fun m => ?_
  rw [← sub_mul, norm_mul, norm_pow]
  refine le_trans (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (abs_le.2 ht))) ?_
  have : ‖φ m‖ ^ 2 - ‖ψ m‖ ^ 2 = inner ℝ ((φ - ψ : Fk n) m) ((φ + ψ : Fk n) m) := by
    rw [lp.coeFn_sub, lp.coeFn_add, Pi.sub_apply, Pi.add_apply, inner_sub_left, inner_add_right, inner_add_right,
      real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm (φ m) (ψ m)]
    ring
  rw [this]
  exact norm_inner_le_norm _ _

theorem M1 {n : ℕ} (f : Lp ℝ 2 (gam n)) : ∃ φ : Fk n,
    (∀ (t : ℝ) (ht : t ∈ Set.Icc (-1 : ℝ) 1), HasSum (fun m => ‖φ m‖ ^ 2 * t ^ m) (inner ℝ (S1 n f) (S2 n ht f))) ∧
    ∀ w : EE n, (inner ℝ f (linL w) : ℝ) ^ 2 ≤ ‖w‖ ^ 2 * ‖φ 1‖ ^ 2 := by
  have hf : f ∈ closure (Set.range (FF (n := n))) := by
    have h1 : f ∈ (Submodule.span ℝ (Set.range (eL (n := n)))).topologicalClosure := by rw [dense_eL]; trivial
    have h2 : (Submodule.span ℝ (Set.range (eL (n := n))) : Set (Lp ℝ 2 (gam n))) = Set.range (FF (n := n)) := by
      rw [← Finsupp.range_linearCombination]; rfl
    rw [← h2]; exact h1
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 hf
  choose α hα using hy
  have hlim' : Filter.Tendsto (fun k => FF (α k)) Filter.atTop (nhds f) := by simpa [hα] using hlim
  have hc : CauchySeq (fun k => WW (α k)) := by
    have h1 := hlim'.cauchySeq
    rw [Metric.cauchySeq_iff] at h1 ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h1 ε hε
    refine ⟨N, fun k hk l hl => ?_⟩
    have := hN k hk l hl
    rw [dist_eq_norm] at this ⊢
    rw [WW_sub, norm_WW, map_sub]; exact this
  obtain ⟨φ, hφ⟩ := cauchySeq_tendsto_of_complete hc
  refine ⟨φ, fun t ht => ?_, fun w => ?_⟩
  · have h1 : Filter.Tendsto (fun k => (inner ℝ (S1 n (FF (α k))) (S2 n ht (FF (α k))) : ℝ)) Filter.atTop
        (nhds (inner ℝ (S1 n f) (S2 n ht f))) :=
      ((S1 n).continuous.tendsto f |>.comp hlim').inner ((S2 n ht).continuous.tendsto f |>.comp hlim')
    have h2 : Filter.Tendsto (fun k => (inner ℝ (S1 n (FF (α k))) (S2 n ht (FF (α k))) : ℝ)) Filter.atTop
        (nhds (∑' m, ‖φ m‖ ^ 2 * t ^ m)) := by
      have h3 : ∀ k, (inner ℝ (S1 n (FF (α k))) (S2 n ht (FF (α k))) : ℝ) = ∑' m, ‖WW (α k) m‖ ^ 2 * t ^ m := by
        intro k
        rw [← (hasSum_VV ht (α k)).tsum_eq]; rfl
      simp_rw [h3]
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h4 : Filter.Tendsto (fun k => ‖WW (α k) - φ‖ * ‖WW (α k) + φ‖) Filter.atTop (nhds (‖φ - φ‖ * ‖φ + φ‖)) :=
        ((hφ.sub_const φ).norm).mul ((hφ.add_const φ).norm)
      rw [sub_self, norm_zero, zero_mul] at h4
      refine squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) h4
      exact tsum_Fk_sub _ _ ht
    rw [tendsto_nhds_unique h1 h2]
    exact (summable_Fk φ ht).hasSum
  · have h1 : Filter.Tendsto (fun k => (inner ℝ (FF (α k)) (linL w) : ℝ) ^ 2) Filter.atTop (nhds ((inner ℝ f (linL w)) ^ 2)) :=
      (hlim'.inner tendsto_const_nhds).pow 2
    have hev : Filter.Tendsto (fun k => WW (α k) 1) Filter.atTop (nhds (φ 1)) :=
      ((lp.lipschitzWith_one_eval (E := fun m : ℕ => Tn n m) 2 1).continuous.tendsto φ).comp hφ
    have h2 : Filter.Tendsto (fun k => ‖w‖ ^ 2 * ‖WW (α k) 1‖ ^ 2) Filter.atTop (nhds (‖w‖ ^ 2 * ‖φ 1‖ ^ 2)) :=
      (hev.norm.pow 2).const_mul _
    refine le_of_tendsto_of_tendsto' h1 h2 fun k => ?_
    have h3 : (inner ℝ (FF (α k)) (linL w) : ℝ) = inner ℝ (VV 1 (α k)) (tens 1 w) := by
      rw [FF, VV, Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum, sum_inner, sum_inner]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [inner_smul_left, inner_smul_left, inner_smul_left, inner_tens, real_inner_comm, linL, eL, inner_L, integral_lin_ex]
      simp [real_inner_comm]
    have h4 : ‖tens 1 w‖ = ‖w‖ := by
      have : ‖tens 1 w‖ ^ 2 = ‖w‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, inner_tens, real_inner_self_eq_norm_sq]; simp
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
    have h5 := abs_real_inner_le_norm (VV 1 (α k)) (tens 1 w)
    rw [h3, h4] at *
    have h6 : WW (α k) 1 = VV 1 (α k) := rfl
    rw [h6, ← sq_abs]
    calc |(inner ℝ (VV 1 (α k)) (tens 1 w) : ℝ)| ^ 2 ≤ (‖VV 1 (α k)‖ * ‖w‖) ^ 2 := by gcongr
      _ = _ := by ring

theorem M1' {n : ℕ} (f : EE n → ℝ) (hf : MemLp f 2 (gam n)) : ∃ c : ℕ → ℝ, (∀ m, 0 ≤ c m) ∧
    (∀ t ∈ Set.Icc (-1 : ℝ) 1, HasSum (fun m => c m * t ^ m) (∫ p, f p.1 * f (mix n t p) ∂((gam n).prod (gam n)))) ∧
    ∀ w : EE n, (∫ x, f x * inner ℝ w x ∂(gam n)) ^ 2 ≤ ‖w‖ ^ 2 * c 1 := by
  obtain ⟨φ, h1, h2⟩ := M1 (hf.toLp f)
  refine ⟨fun m => ‖φ m‖ ^ 2, fun m => by positivity, fun t ht => ?_, fun w => ?_⟩
  · rw [← inner_S ht hf hf]; exact h1 t ht
  · have := h2 w
    rwa [linL, inner_L] at this

/-! ### Matrices -/

def IsSign {ι : Type*} (x : ι → ℝ) : Prop := ∀ i, x i = 1 ∨ x i = -1

lemma abs_sign {r : ℝ} (h : r = 1 ∨ r = -1) : |r| = 1 := by rcases h with h | h <;> simp [h]

lemma form_le_sum {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (M : Fin m → Fin n → ℝ) (hM : ∀ i j, |M i j| ≤ 1) :
    ∑ i, ∑ j, A i j * M i j ≤ ∑ i, ∑ j, |A i j| := by
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  calc A i j * M i j ≤ |A i j * M i j| := le_abs_self _
    _ = |A i j| * |M i j| := abs_mul _ _
    _ ≤ |A i j| * 1 := by gcongr; exact hM i j
    _ = _ := mul_one _

lemma opt_bdd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    BddAbove {r | ∃ (x : Fin m → ℝ) (y : Fin n → ℝ), (∀ i, x i = 1 ∨ x i = -1) ∧ (∀ j, y j = 1 ∨ y j = -1) ∧
    r = ∑ i, ∑ j, A i j * (x i * y j)} := by
  refine ⟨∑ i, ∑ j, |A i j|, ?_⟩
  rintro r ⟨x, y, hx, hy, rfl⟩
  refine form_le_sum A (fun i j => x i * y j) fun i j => ?_
  rw [abs_mul, abs_sign (hx i), abs_sign (hy j)]; norm_num

lemma le_opt {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {x : Fin m → ℝ} {y : Fin n → ℝ} (hx : IsSign x) (hy : IsSign y) :
    ∑ i, ∑ j, A i j * (x i * y j) ≤ opt A :=
  le_csSup (opt_bdd A) ⟨x, y, hx, hy, rfl⟩

lemma sdp_bdd {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    BddAbove {r | ∃ (d : ℕ) (u : Fin m → EuclideanSpace ℝ (Fin d)) (v : Fin n → EuclideanSpace ℝ (Fin d)),
    (∀ i, ‖u i‖ = 1) ∧ (∀ j, ‖v j‖ = 1) ∧ r = ∑ i, ∑ j, A i j * inner ℝ (u i) (v j)} := by
  refine ⟨∑ i, ∑ j, |A i j|, ?_⟩
  rintro r ⟨d, u, v, hu, hv, rfl⟩
  refine form_le_sum A (fun i j => inner ℝ (u i) (v j)) fun i j => ?_
  have := abs_real_inner_le_norm (u i) (v j)
  rwa [hu, hv, one_mul] at this

lemma le_sdp {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {ι : Type*} [Fintype ι] {u : Fin m → EuclideanSpace ℝ ι}
    {v : Fin n → EuclideanSpace ℝ ι} (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) :
    ∑ i, ∑ j, A i j * inner ℝ (u i) (v j) ≤ sdp A := by
  let e := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (Fintype.equivFin ι)
  refine le_csSup (sdp_bdd A) ⟨Fintype.card ι, fun i => e (u i), fun j => e (v j), fun i => ?_, fun j => ?_, ?_⟩
  · rw [e.norm_map, hu]
  · rw [e.norm_map, hv]
  · simp_rw [e.inner_map_map]

lemma opt_neg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : opt (-A) = opt A := by
  unfold opt
  congr 1
  ext r
  constructor
  · rintro ⟨x, y, hx, hy, rfl⟩
    refine ⟨-x, y, fun i => ?_, hy, ?_⟩
    · rcases hx i with h | h <;> simp [h]
    · simp
  · rintro ⟨x, y, hx, hy, rfl⟩
    refine ⟨-x, y, fun i => ?_, hy, ?_⟩
    · rcases hx i with h | h <;> simp [h]
    · simp

lemma opt_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ opt A := by
  have h1 := le_opt A (x := fun _ => 1) (y := fun _ => 1) (fun _ => Or.inl rfl) (fun _ => Or.inl rfl)
  have h2 := le_opt (-A) (x := fun _ => 1) (y := fun _ => 1) (fun _ => Or.inl rfl) (fun _ => Or.inl rfl)
  rw [opt_neg] at h2
  simp at h1 h2
  linarith

lemma opt_pos {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ} (hA : A ≠ 0) : 0 < opt A := by
  rcases (opt_nonneg A).lt_or_eq with h | h
  · exact h
  exfalso
  apply hA
  have hz : ∀ (x : Fin m → ℝ) (y : Fin n → ℝ), IsSign x → IsSign y → ∑ i, ∑ j, A i j * (x i * y j) = 0 := by
    intro x y hx hy
    have h1 := le_opt A hx hy
    have h2 := le_opt (-A) hx hy
    rw [opt_neg] at h2
    simp at h2
    linarith
  ext i0 j0
  let x1 : Fin m → ℝ := fun _ => 1
  let x2 : Fin m → ℝ := fun i => if i = i0 then -1 else 1
  let y1 : Fin n → ℝ := fun _ => 1
  let y2 : Fin n → ℝ := fun j => if j = j0 then -1 else 1
  have s1 : IsSign x1 := fun _ => Or.inl rfl
  have s2 : IsSign x2 := fun i => by by_cases h : i = i0 <;> simp [x2, h]
  have s3 : IsSign y1 := fun _ => Or.inl rfl
  have s4 : IsSign y2 := fun i => by by_cases h : i = j0 <;> simp [y2, h]
  have h0 : ∑ i, ∑ j, A i j * ((x1 i - x2 i) * (y1 j - y2 j)) = 0 := by
    have : ∀ i j, A i j * ((x1 i - x2 i) * (y1 j - y2 j)) =
      A i j * (x1 i * y1 j) - A i j * (x2 i * y1 j) - A i j * (x1 i * y2 j) + A i j * (x2 i * y2 j) := by
      intro i j; ring
    simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hz _ _ s1 s3, hz _ _ s2 s3, hz _ _ s1 s4, hz _ _ s2 s4]; simp
  rw [Finset.sum_eq_single i0, Finset.sum_eq_single j0] at h0
  · simp [x1, x2, y1, y2] at h0
    simpa using h0
  · intro j _ hj; simp [y1, y2, hj]
  · simp
  · intro i _ hi; simp [x1, x2, hi]
  · simp

lemma sdp_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : 0 ≤ sdp A := by
  have h1 := le_sdp A (u := fun _ => EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (v := fun _ => EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    (by simp) (by simp)
  have h2 := le_sdp A (u := fun _ => -EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (v := fun _ => EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    (by simp) (by simp)
  simp at h1 h2
  linarith

lemma sdp_le_of {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {C : ℝ}
    (h : ∀ (d : ℕ) (u : Fin m → EE d) (v : Fin n → EE d), (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
      ∑ i, ∑ j, A i j * inner ℝ (u i) (v j) ≤ C) : sdp A ≤ C := by
  refine csSup_le ?_ ?_
  · exact ⟨_, 1, fun _ => EuclideanSpace.single 0 1, fun _ => EuclideanSpace.single 0 1, by simp, by simp, rfl⟩
  · rintro r ⟨d, u, v, hu, hv, rfl⟩; exact h d u v hu hv

noncomputable def tpow {d : ℕ} (m : ℕ) (a : EE d) : EuclideanSpace ℝ (Fin m → Fin d) :=
  WithLp.toLp 2 (fun i => ∏ j, a (i j))

lemma inner_tpow {n : ℕ} (m : ℕ) (a b : EE n) : inner ℝ (tpow m a) (tpow m b) = (inner ℝ a b : ℝ) ^ m := by
  simp only [tpow, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => Finset.univ) (fun _ i => b i * a i)]
  simp

lemma norm_tpow {n : ℕ} (m : ℕ) (a : EE n) (ha : ‖a‖ = 1) : ‖tpow m a‖ = 1 := by
  have : ‖tpow m a‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_tpow, real_inner_self_eq_norm_sq, ha]; simp
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 this

/-- Tensor powers: the entrywise powers of the Gram matrix are dominated by `SDP`. -/
lemma abs_pow_form_le {m n d : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) {u : Fin m → EE d} {v : Fin n → EE d}
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) (k : ℕ) :
    |∑ i, ∑ j, A i j * (inner ℝ (u i) (v j) : ℝ) ^ k| ≤ sdp A := by
  rw [abs_le']
  constructor
  · have := le_sdp A (u := fun i => tpow k (u i)) (v := fun j => tpow k (v j)) (fun i => norm_tpow k _ (hu i)) (fun j => norm_tpow k _ (hv j))
    simpa only [inner_tpow] using this
  · have := le_sdp A (u := fun i => -tpow k (u i)) (v := fun j => tpow k (v j)) (fun i => by rw [norm_neg]; exact norm_tpow k _ (hu i)) (fun j => norm_tpow k _ (hv j))
    simpa only [inner_neg_left, inner_tpow, mul_neg, Finset.sum_neg_distrib] using this

/-- The convex class of sequences used for the upper bound. -/
def Good (c : ℕ → ℝ) : Prop :=
  Summable (fun m => |c m|) ∧ ∀ (m n d : ℕ) (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin m → EE d) (v : Fin n → EE d),
    (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
    ∑' k : ℕ, c (2 * k + 1) * ∑ i, ∑ j, A i j * (inner ℝ (u i) (v j) : ℝ) ^ (2 * k + 1) ≤ opt A

lemma summable_odd {c : ℕ → ℝ} (hc : Summable (fun m => |c m|)) (r : ℕ) : Summable (fun k : ℕ => |c (2 * k + r)|) :=
  hc.comp_injective (i := fun k : ℕ => 2 * k + r) (fun a b h => by simpa using h)

lemma summable_good {m n d : ℕ} {c : ℕ → ℝ} (hc : Summable (fun m => |c m|)) (A : Matrix (Fin m) (Fin n) ℝ) {u : Fin m → EE d} {v : Fin n → EE d}
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) :
    Summable (fun k : ℕ => c (2 * k + 1) * ∑ i, ∑ j, A i j * (inner ℝ (u i) (v j) : ℝ) ^ (2 * k + 1)) := by
  refine ((summable_odd hc 1).mul_right (sdp A)).of_norm_bounded fun k => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (abs_pow_form_le A hu hv _) (abs_nonneg _)

lemma good_value {c : ℕ → ℝ} (h : Good c) {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (c 1 - ∑' k : ℕ, |c (2 * k + 3)|) * sdp A ≤ opt A := by
  set val := c 1 - ∑' k : ℕ, |c (2 * k + 3)| with hval
  rcases le_or_gt val 0 with h0 | h0
  · exact (mul_nonpos_of_nonpos_of_nonneg h0 (sdp_nonneg A)).trans (opt_nonneg A)
  have hT : 0 ≤ ∑' k : ℕ, |c (2 * k + 3)| := tsum_nonneg fun _ => abs_nonneg _
  have hc1 : 0 < c 1 := by linarith
  have key : ∀ (d : ℕ) (u : Fin m → EE d) (v : Fin n → EE d), (∀ i, ‖u i‖ = 1) → (∀ j, ‖v j‖ = 1) →
      ∑ i, ∑ j, A i j * inner ℝ (u i) (v j) ≤ (opt A + (∑' k : ℕ, |c (2 * k + 3)|) * sdp A) / c 1 := by
    intro d u v hu hv
    rw [le_div_iff₀ hc1]
    have h1 := h.2 m n d A u v hu hv
    have hs := summable_good h.1 A hu hv
    have hsh : ∀ k : ℕ, 2 * (k + 1) + 1 = 2 * k + 3 := fun k => by ring
    have hs3 := (summable_nat_add_iff 1).2 hs
    rw [hs.tsum_eq_zero_add] at h1
    simp only [hsh] at h1 hs3
    have h2 : -((∑' k : ℕ, |c (2 * k + 3)|) * sdp A) ≤
        ∑' k : ℕ, c (2 * k + 3) * ∑ i, ∑ j, A i j * (inner ℝ (u i) (v j) : ℝ) ^ (2 * k + 3) := by
      rw [← tsum_mul_right, ← tsum_neg]
      refine Summable.tsum_le_tsum (fun k => ?_) (((summable_odd h.1 3).mul_right _).neg) hs3
      have h3 := abs_pow_form_le A hu hv (2 * k + 3)
      have h4 : |c (2 * k + 3) * ∑ i, ∑ j, A i j * (inner ℝ (u i) (v j) : ℝ) ^ (2 * k + 3)| ≤ |c (2 * k + 3)| * sdp A := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left h3 (abs_nonneg _)
      exact (abs_le.1 h4).1
    simp only [mul_zero, zero_add, pow_one] at h1
    nlinarith
  have h5 := sdp_le_of A key
  rw [le_div_iff₀ hc1] at h5
  nlinarith

lemma good_convex : Convex ℝ {c | Good c} := by
  intro c hc c' hc' a b ha hb hab
  have hs : Summable (fun m => |(a • c + b • c') m|) := by
    refine ((hc.1.mul_left a).add (hc'.1.mul_left b)).of_nonneg_of_le (fun _ => abs_nonneg _) fun m => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
  refine ⟨hs, fun m n d A u v hu hv => ?_⟩
  have h1 := hc.2 m n d A u v hu hv
  have h2 := hc'.2 m n d A u v hu hv
  have e : ∀ k : ℕ, (a • c + b • c') (2 * k + 1) * ∑ i, ∑ j, A i j * (inner ℝ (u i) (v j) : ℝ) ^ (2 * k + 1)
      = a * (c (2 * k + 1) * ∑ i, ∑ j, A i j * (inner ℝ (u i) (v j) : ℝ) ^ (2 * k + 1))
        + b * (c' (2 * k + 1) * ∑ i, ∑ j, A i j * (inner ℝ (u i) (v j) : ℝ) ^ (2 * k + 1)) := by
    intro k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  simp_rw [e]
  rw [((summable_good hc.1 A hu hv).mul_left a).tsum_add ((summable_good hc'.1 A hu hv).mul_left b), tsum_mul_left, tsum_mul_left]
  calc _ ≤ a * opt A + b * opt A := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    _ = opt A := by rw [← add_mul, hab, one_mul]

lemma good_zero : Good (fun _ => 0) := by
  refine ⟨by simpa using summable_zero, fun m n d A u v _ _ => ?_⟩
  simp [opt_nonneg]

/-- Krivine rounding. -/
lemma kernel_form_le {n : ℕ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f g : Ω → EuclideanSpace ℝ (Fin n) → ℝ} (hfm : Measurable (Function.uncurry f)) (hgm : Measurable (Function.uncurry g))
    (hf : ∀ ω x, f ω x = 1 ∨ f ω x = -1) (hg : ∀ ω x, g ω x = 1 ∨ g ω x = -1)
    {m k d : ℕ} (A : Matrix (Fin m) (Fin k) ℝ) {u : Fin m → EE d} {v : Fin k → EE d}
    (hu : ∀ i, ‖u i‖ = 1) (hv : ∀ j, ‖v j‖ = 1) :
    ∑ i, ∑ j, A i j * kernel P f g (inner ℝ (u i) (v j)) ≤ opt A := by
  have hfx : ∀ ω, Measurable (f ω) := fun ω => hfm.comp measurable_prodMk_left
  have hgx : ∀ ω, Measurable (g ω) := fun ω => hgm.comp measurable_prodMk_left
  let Γ : Measure (Fin d → EE n) := Measure.pi (fun _ : Fin d => gam n)
  have hker : ∀ i j, kernel P f g (inner ℝ (u i) (v j)) =
      ∫ q : Ω × (Fin d → EE n), f q.1 (∑ l, u i l • q.2 l) * g q.1 (∑ l, v j l • q.2 l) ∂(P.prod Γ) := by
    intro i j
    set t : ℝ := inner ℝ (u i) (v j) with ht
    rw [integral_prod]
    · unfold kernel
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only
      have hF : Measurable (fun p : EE n × EE n => f ω p.1 * g ω p.2) := by
        have := hfx ω; have := hgx ω; fun_prop
      have hm1 : Measurable (fun G : Fin d → EE n => (∑ l, u i l • G l, ∑ l, v j l • G l)) := by fun_prop
      have hm2 : Measurable (fun p : EE n × EE n => (p.1, mix n t p)) := by
        have := (continuous_mix n t).measurable
        fun_prop
      have h1 : ∫ G, f ω (∑ l, u i l • G l) * g ω (∑ l, v j l • G l) ∂Γ
          = ∫ p, f ω p.1 * g ω p.2 ∂(Γ.map (fun G => (∑ l, u i l • G l, ∑ l, v j l • G l))) :=
        (integral_map hm1.aemeasurable hF.aestronglyMeasurable).symm
      rw [h1, law_joint (u i) (v j) (hu i) (hv j), integral_map hm2.aemeasurable hF.aestronglyMeasurable, integral_prod]
      · rfl
      · refine Integrable.of_bound (C := 1) (hF.comp hm2).aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
        simp only
        rw [Real.norm_eq_abs, abs_mul, abs_sign (hf _ _), abs_sign (hg _ _), one_mul]
    · refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun p => ?_)
      · have h1 : Measurable (fun q : Ω × (Fin d → EE n) => f q.1 (∑ l, u i l • q.2 l)) :=
          hfm.comp (g := Function.uncurry f) (f := fun q : Ω × (Fin d → EE n) => (q.1, ∑ l, u i l • q.2 l)) (by fun_prop)
        have h2 : Measurable (fun q : Ω × (Fin d → EE n) => g q.1 (∑ l, v j l • q.2 l)) :=
          hgm.comp (g := Function.uncurry g) (f := fun q : Ω × (Fin d → EE n) => (q.1, ∑ l, v j l • q.2 l)) (by fun_prop)
        exact (h1.mul h2).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_sign (hf _ _), abs_sign (hg _ _), one_mul]
  have hint : ∀ i j, Integrable (fun q : Ω × (Fin d → EE n) => f q.1 (∑ l, u i l • q.2 l) * g q.1 (∑ l, v j l • q.2 l)) (P.prod Γ) := by
    intro i j
    refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun p => ?_)
    · have h1 : Measurable (fun q : Ω × (Fin d → EE n) => f q.1 (∑ l, u i l • q.2 l)) :=
        hfm.comp (g := Function.uncurry f) (f := fun q : Ω × (Fin d → EE n) => (q.1, ∑ l, u i l • q.2 l)) (by fun_prop)
      have h2 : Measurable (fun q : Ω × (Fin d → EE n) => g q.1 (∑ l, v j l • q.2 l)) :=
        hgm.comp (g := Function.uncurry g) (f := fun q : Ω × (Fin d → EE n) => (q.1, ∑ l, v j l • q.2 l)) (by fun_prop)
      exact (h1.mul h2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_sign (hf _ _), abs_sign (hg _ _), one_mul]
  simp_rw [hker, ← integral_const_mul]
  have e1 : ∀ i, ∑ j, ∫ q : Ω × (Fin d → EE n), A i j * (f q.1 (∑ l, u i l • q.2 l) * g q.1 (∑ l, v j l • q.2 l)) ∂(P.prod Γ)
      = ∫ q : Ω × (Fin d → EE n), ∑ j, A i j * (f q.1 (∑ l, u i l • q.2 l) * g q.1 (∑ l, v j l • q.2 l)) ∂(P.prod Γ) := by
    intro i
    rw [integral_finsetSum]
    intro j _; exact (hint i j).const_mul _
  simp_rw [e1]
  rw [← integral_finsetSum]
  · calc _ ≤ ∫ q : Ω × (Fin d → EE n), opt A ∂(P.prod Γ) := by
          refine integral_mono ?_ (integrable_const _) fun q => ?_
          · refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (hint i j).const_mul _
          · exact le_opt A (x := fun i => f q.1 (∑ l, u i l • q.2 l)) (y := fun j => g q.1 (∑ l, v j l • q.2 l))
              (fun i => hf _ _) (fun j => hg _ _)
      _ = opt A := by simp
  · intro i _
    exact integrable_finsetSum _ fun j _ => (hint i j).const_mul _

lemma scheme_good {c : ℕ → ℝ} (hc : c ∈ schemeCoeffs) : Good c := by
  obtain ⟨n, Ω, _, P, f, g, -, hP, hfm, hgm, hf, hg, -, -, hs, hH⟩ := hc
  refine ⟨hs, fun m k d A u v hu hv => ?_⟩
  have hmem : ∀ i j, (inner ℝ (u i) (v j) : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by
    intro i j
    have := abs_real_inner_le_norm (u i) (v j)
    rw [hu, hv, one_mul] at this
    exact abs_le.mp this
  have h1 := kernel_form_le (P := P) hfm hgm hf hg A hu hv
  have h2 := kernel_form_le (P := P) hfm hgm hf hg (-A) (u := fun i => -u i) (v := v) (by simpa using hu) hv
  rw [opt_neg] at h2
  simp only [inner_neg_left, Matrix.neg_apply] at h2
  have hodd : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasSum (fun k : ℕ => c (2 * k + 1) * t ^ (2 * k + 1)) ((kernel P f g t - kernel P f g (-t)) / 2) := by
    intro t ht
    have a1 := hH t ht
    have a2 := hH (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have a3 := (a1.sub a2).div_const 2
    have a4 : HasSum (fun k : ℕ => (c (2 * k + 1) * t ^ (2 * k + 1) - c (2 * k + 1) * (-t) ^ (2 * k + 1)) / 2)
        ((kernel P f g t - kernel P f g (-t)) / 2) := by
      have hinj : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by simpa using h
      refine (hinj.hasSum_iff ?_).2 a3
      intro x hx
      have hev : Even x := by
        by_contra hne
        rw [Nat.not_even_iff_odd] at hne
        obtain ⟨k, hk⟩ := hne
        exact hx ⟨k, hk.symm⟩
      rw [hev.neg_pow]; ring
    refine a4.congr_fun fun k => ?_
    rw [Odd.neg_pow (⟨k, rfl⟩ : Odd (2 * k + 1))]; ring
  have h3 : HasSum (fun k' : ℕ => c (2 * k' + 1) * ∑ i, ∑ j, A i j * (inner ℝ (u i) (v j) : ℝ) ^ (2 * k' + 1))
      (∑ i, ∑ j, A i j * ((kernel P f g (inner ℝ (u i) (v j)) - kernel P f g (-inner ℝ (u i) (v j))) / 2)) := by
    have : ∀ k' : ℕ, c (2 * k' + 1) * ∑ i, ∑ j, A i j * (inner ℝ (u i) (v j) : ℝ) ^ (2 * k' + 1)
        = ∑ i, ∑ j, A i j * (c (2 * k' + 1) * (inner ℝ (u i) (v j) : ℝ) ^ (2 * k' + 1)) := by
      intro k'
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    simp_rw [this]
    exact hasSum_sum fun i _ => hasSum_sum fun j _ => (hodd _ (hmem i j)).mul_left _
  rw [h3.tsum_eq]
  have e : ∑ i, ∑ j, A i j * ((kernel P f g (inner ℝ (u i) (v j)) - kernel P f g (-inner ℝ (u i) (v j))) / 2)
      = (∑ i, ∑ j, A i j * kernel P f g (inner ℝ (u i) (v j)) + ∑ i, ∑ j, -A i j * kernel P f g (-inner ℝ (u i) (v j))) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [e]; linarith

/-- Duality for finite matrices. -/
lemma farkas {M d : ℕ} {K : ℝ} (w : Fin M → EE d) (hw : ∀ i, ‖w i‖ = 1)
    (hK : ∀ A : Matrix (Fin M) (Fin M) ℝ, sdp A ≤ K * opt A) (hK0 : 0 < K) :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (x y : ι → Fin M → ℝ), (∀ s, 0 ≤ p s) ∧ ∑ s, p s = 1 ∧
      (∀ s, IsSign (x s)) ∧ (∀ s, IsSign (y s)) ∧
      ∀ i j, ∑ s, p s * (x s i * y s j) = (1 / K) * inner ℝ (w i) (w j) := by
  let T : Set (Fin M → Fin M → ℝ) := {z | ∃ x y : Fin M → ℝ, IsSign x ∧ IsSign y ∧ z = fun i j => x i * y j}
  have hfin : T.Finite := by
    have h1 : ({x : Fin M → ℝ | IsSign x}).Finite := by
      have : ({x : Fin M → ℝ | IsSign x}) = {x : Fin M → ℝ | ∀ i, x i ∈ ({1, -1} : Set ℝ)} := by
        ext x; simp [IsSign]
      rw [this]
      exact Set.Finite.pi' fun _ => by simp
    refine ((h1.prod h1).image (fun q : (Fin M → ℝ) × (Fin M → ℝ) => (fun i j => q.1 i * q.2 j : Fin M → Fin M → ℝ))).subset ?_
    rintro z ⟨x, y, hx, hy, rfl⟩
    exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
  let pt : Fin M → Fin M → ℝ := fun i j => (1 / K) * inner ℝ (w i) (w j)
  have hmem : pt ∈ convexHull ℝ T := by
    by_contra hnot
    obtain ⟨φ, r, h1, h2⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ T) (Set.Finite.isCompact_convexHull ℝ hfin).isClosed hnot
    let A : Matrix (Fin M) (Fin M) ℝ := fun i j => φ (Pi.single i (Pi.single j 1))
    have hφ : ∀ z : Fin M → Fin M → ℝ, φ z = ∑ i, ∑ j, A i j * z i j := by
      intro z
      have hz : z = ∑ i, ∑ j, z i j • (Pi.single i (Pi.single j (1 : ℝ)) : Fin M → Fin M → ℝ) := by
        ext a b
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
        · simp
        · intro j _ hj; simp [Ne.symm hj]
        · simp
        · intro i _ hi; simp [Pi.single_apply, Ne.symm hi]
        · simp
      conv_lhs => rw [hz]
      simp only [map_sum, map_smul, smul_eq_mul, A]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    have h3 : opt A ≤ r := by
      refine csSup_le ⟨_, fun _ => 1, fun _ => 1, fun _ => Or.inl rfl, fun _ => Or.inl rfl, rfl⟩ ?_
      rintro q ⟨x, y, hx, hy, rfl⟩
      have := h1 (fun i j => x i * y j) (subset_convexHull ℝ T ⟨x, y, hx, hy, rfl⟩)
      rw [hφ] at this; exact this.le
    have h4 : φ pt ≤ opt A := by
      rw [hφ]
      have e : ∑ i, ∑ j, A i j * pt i j = (1 / K) * ∑ i, ∑ j, A i j * inner ℝ (w i) (w j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [pt]; ring
      rw [e, one_div, inv_mul_le_iff₀ hK0]
      exact (le_sdp A hw hw).trans (hK A)
    linarith
  rw [mem_convexHull_iff_exists_fintype] at hmem
  obtain ⟨ι, hι, p, z, hp, hp1, hz, hsum⟩ := hmem
  choose x y hx hy hxy using hz
  refine ⟨ι, hι, p, x, y, hp, hp1, hx, hy, fun i j => ?_⟩
  have := congrFun (congrFun hsum i) j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hxy] at this
  exact this

/-! ### Construction of near-optimal schemes -/

lemma integral_abs_gaussian : ∫ y, |y| ∂(gaussianReal 0 1) = 2 * (√(2 * Real.pi))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h1 : ∀ y : ℝ, gaussianPDFReal 0 1 y • |y| = (fun z : ℝ => (√(2 * Real.pi))⁻¹ * (z ^ (1 : ℝ) * Real.exp (-(1 / 2) * z ^ (2 : ℝ)))) |y| := by
    intro y
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero, Real.rpow_one, Real.rpow_two, sq_abs]
    rw [show -y ^ 2 / 2 = -(1 / 2) * y ^ 2 by ring]; ring
  simp_rw [h1]
  rw [integral_comp_abs (f := fun z : ℝ => (√(2 * Real.pi))⁻¹ * (z ^ (1 : ℝ) * Real.exp (-(1 / 2) * z ^ (2 : ℝ)))), integral_const_mul,
    integral_rpow_mul_exp_neg_mul_rpow (by norm_num) (by norm_num) (by norm_num)]
  have : (1 / 2 : ℝ) ^ (-((1 : ℝ) + 1) / 2) = 2 := by
    rw [show (-((1 : ℝ) + 1) / 2) = -1 by norm_num, Real.rpow_neg_one]; norm_num
  rw [this, show ((1 : ℝ) + 1) / 2 = 1 by norm_num, Real.Gamma_one]
  ring

/-- The sign scheme in dimension one has a positive value. -/
lemma sign_scheme : ∃ c ∈ schemeCoeffs, (∀ m, 0 ≤ c m) ∧ HasSum c 1 ∧ 1 / 2 < c 1 := by
  let w : EE 1 := EuclideanSpace.single 0 1
  have hw : ‖w‖ = 1 := by simp [w]
  have hwx : ∀ x : EE 1, (inner ℝ w x : ℝ) = x 0 := by intro x; simp [w, EuclideanSpace.inner_single_left]
  let s : EE 1 → ℝ := fun x => if 0 < x 0 then 1 else -1
  have hsm : Measurable s := by
    refine Measurable.ite ?_ measurable_const measurable_const
    exact measurableSet_lt measurable_const (by fun_prop)
  have hss : ∀ x, s x = 1 ∨ s x = -1 := by intro x; by_cases h : 0 < x 0 <;> simp [s, h]
  have hodd : ∀ x, x ≠ 0 → s (-x) = -s x := by
    intro x hx
    have h0 : x 0 ≠ 0 := by
      intro h; apply hx; ext i; fin_cases i; simpa using h
    rcases lt_or_gt_of_ne h0 with h | h
    · simp [s, h, not_lt.2 h.le]
    · simp [s, h, not_lt.2 h.le]
  have hmem : MemLp s 2 (gam 1) := by
    refine MemLp.of_bound hsm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_sign (hss x)]
  obtain ⟨c, hc0, hcs, hc1⟩ := M1' s hmem
  have hone : HasSum c 1 := by
    have h := hcs 1 (by constructor <;> norm_num)
    simp only [one_pow, mul_one] at h
    have : ∫ p : EE 1 × EE 1, s p.1 * s (mix 1 1 p) ∂((gam 1).prod (gam 1)) = 1 := by
      have : ∀ p : EE 1 × EE 1, s p.1 * s (mix 1 1 p) = 1 := by
        intro p
        have : mix 1 1 p = p.1 := by simp [mix]
        rw [this]; rcases hss p.1 with h | h <;> simp [h]
      simp_rw [this]; simp
    rwa [this] at h
  have hsum : Summable (fun m => |c m|) := by
    simp_rw [abs_of_nonneg (hc0 _)]; exact hone.summable
  refine ⟨c, ⟨1, Unit, inferInstance, Measure.dirac (), fun _ => s, fun _ => s, one_pos, inferInstance, ?_, ?_, fun _ => hss, fun _ => hss,
    fun _ => hodd, fun _ => hodd, hsum, fun t ht => ?_⟩, hc0, hone, ?_⟩
  · exact hsm.comp measurable_snd
  · exact hsm.comp measurable_snd
  · have h := hcs t ht
    rw [integral_prod] at h
    · unfold kernel; rw [integral_dirac]; exact h
    · refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun p => ?_)
      · exact ((hsm.comp measurable_fst).mul (hsm.comp (continuous_mix 1 t).measurable)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_sign (hss _), abs_sign (hss _), one_mul]
  · have h := hc1 w
    have e : ∫ x, s x * inner ℝ w x ∂(gam 1) = 2 * (√(2 * Real.pi))⁻¹ := by
      have e1 : ∀ x : EE 1, s x * inner ℝ w x = |(inner ℝ w x : ℝ)| := by
        intro x
        rw [hwx]
        by_cases h : 0 < x 0
        · simp [s, h, abs_of_pos h]
        · simp [s, h, abs_of_nonpos (not_lt.1 h)]
      simp_rw [e1]
      have e2 := map_inner_gam w
      rw [hw] at e2
      have e3 : (1 ^ 2 : ℝ).toNNReal = 1 := by simp
      rw [e3] at e2
      rw [← integral_abs_gaussian, ← e2, integral_map (by fun_prop) (by fun_prop)]
    rw [e, hw, mul_pow, inv_pow, Real.sq_sqrt (by positivity)] at h
    have hpi := Real.pi_lt_four
    have hpi0 := Real.pi_pos
    have : (1 : ℝ) / 2 < 2 ^ 2 * (2 * Real.pi)⁻¹ := by
      rw [← div_eq_mul_inv, div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith

/-- First absolute moment of the norm of a standard Gaussian vector. -/
lemma norm_lower : ∃ v : ℝ, 0 ≤ v ∧ ∀ N : ℕ, 0 < N → √N * (1 - v / (2 * N)) ≤ ∫ x, ‖x‖ ∂(gam N) := by
  have hid : ∀ q : ℝ≥0, MemLp (id : ℝ → ℝ) q (gaussianReal 0 1) := fun q => memLp_id_gaussianReal q
  have hsq : MemLp (fun y : ℝ => y ^ 2) 2 (gaussianReal 0 1) := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    have := (hid 4).integrable_norm_pow (p := 4) (by norm_num)
    refine this.congr (Filter.Eventually.of_forall fun x => ?_)
    simp only [id, Real.norm_eq_abs]
    rw [← pow_mul]; exact (Even.pow_abs (by decide) x)
  refine ⟨Var[fun y : ℝ => y ^ 2; gaussianReal 0 1], variance_nonneg _ _, fun N hN => ?_⟩
  set v := Var[fun y : ℝ => y ^ 2; gaussianReal 0 1] with hv
  let PP : Measure (Fin N → ℝ) := Measure.pi (fun _ => gaussianReal 0 1)
  have hE1 : ∫ y, y ^ 2 ∂(gaussianReal 0 1) = 1 := by
    have h := variance_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_sub (hid 2)] at h
    simpa using h
  let Q : (Fin N → ℝ) → ℝ := ∑ i, fun ω => (ω i) ^ 2
  have hQ : ∀ ω, Q ω = ∑ i, (ω i) ^ 2 := fun ω => by simp [Q]
  have hcomp : ∀ i : Fin N, MemLp (fun ω : Fin N → ℝ => (ω i) ^ 2) 2 PP := fun i =>
    hsq.comp_measurePreserving (measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) i)
  have hQm : MemLp Q 2 PP := memLp_finset_sum' _ fun i _ => hcomp i
  have hQ1 : ∫ ω, Q ω ∂PP = N := by
    simp_rw [hQ]
    rw [integral_finsetSum _ fun i _ => (hcomp i).integrable (by norm_num)]
    have : ∀ i : Fin N, ∫ ω, (ω i) ^ 2 ∂PP = 1 := by
      intro i
      have h := measurePreserving_eval (fun _ : Fin N => gaussianReal 0 1) i
      have h2 := integral_map (μ := PP) h.measurable.aemeasurable (f := fun y : ℝ => y ^ 2) (by fun_prop)
      rw [h.map_eq, hE1] at h2
      exact h2.symm
    simp [this]
  have hVar : Var[Q; PP] = N * v := by
    have := variance_sum_pi (μ := fun _ : Fin N => gaussianReal 0 1) (X := fun _ y => y ^ 2) (fun _ => hsq)
    rw [this]; simp [hv]
  have hQ2 : ∫ ω, Q ω ^ 2 ∂PP = N * v + N ^ 2 := by
    rw [variance_eq_sub hQm, hQ1] at hVar
    have : ∫ ω, (Q ^ 2) ω ∂PP = ∫ ω, Q ω ^ 2 ∂PP := rfl
    linarith
  have hnorm : ∀ ω : Fin N → ℝ, ‖(WithLp.toLp 2 ω : EE N)‖ ^ 2 = Q ω := by
    intro ω; rw [EuclideanSpace.real_norm_sq_eq, hQ]
  have hmap : ∫ x, ‖x‖ ∂(gam N) = ∫ ω, ‖(WithLp.toLp 2 ω : EE N)‖ ∂PP := by
    have : gam N = PP.map (WithLp.toLp 2) := (map_pi_eq_stdGaussian (ι := Fin N)).symm
    rw [this, integral_map (by fun_prop) (by fun_prop)]
  rw [hmap]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 hNr
  have hsN2 : √(N : ℝ) ^ 2 = N := Real.sq_sqrt hNr.le
  have hptw : ∀ ω : Fin N → ℝ, (3 / (2 * √N)) * Q ω - (1 / (2 * N * √N)) * Q ω ^ 2 ≤ ‖(WithLp.toLp 2 ω : EE N)‖ := by
    intro ω
    rw [← hnorm]
    set r := ‖(WithLp.toLp 2 ω : EE N)‖ with hr
    have hr0 : 0 ≤ r := norm_nonneg _
    have h1 : r - ((3 / (2 * √N)) * r ^ 2 - (1 / (2 * N * √N)) * (r ^ 2) ^ 2) = r * (r - √N) ^ 2 * (r + 2 * √N) / (2 * N * √N) := by
      set q := √(N : ℝ) with hq
      rw [← hsN2]; field_simp; ring
    have h2 : 0 ≤ r * (r - √N) ^ 2 * (r + 2 * √N) / (2 * N * √N) := by positivity
    linarith
  have hQi : Integrable Q PP := hQm.integrable (by norm_num)
  have hQ2i : Integrable (fun ω => Q ω ^ 2) PP := hQm.integrable_sq
  have hni : Integrable (fun ω : Fin N → ℝ => ‖(WithLp.toLp 2 ω : EE N)‖) PP := by
    have h1 : MemLp (fun ω : Fin N → ℝ => ‖(WithLp.toLp 2 ω : EE N)‖) 2 PP := by
      rw [memLp_two_iff_integrable_sq (by fun_prop)]
      simp_rw [hnorm]; exact hQi
    exact h1.integrable (by norm_num)
  calc √N * (1 - v / (2 * N)) = (3 / (2 * √N)) * N - (1 / (2 * N * √N)) * (N * v + N ^ 2) := by
        set q := √(N : ℝ) with hq
        rw [← hsN2]; field_simp; ring
    _ = ∫ ω, ((3 / (2 * √N)) * Q ω - (1 / (2 * N * √N)) * Q ω ^ 2) ∂PP := by
        rw [integral_sub (hQi.const_mul _) (hQ2i.const_mul _), integral_const_mul, integral_const_mul, hQ1, hQ2]
    _ ≤ _ := integral_mono ((hQi.const_mul _).sub (hQ2i.const_mul _)) hni hptw

/-- A measurable odd discretization of `x / ‖x‖` with finitely many values. -/
lemma net {N : ℕ} (hN : 0 < N) {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    ∃ (M : ℕ) (w : Fin M → EE N) (J : EE N → Fin M) (σ : EE N → ℝ), (∀ i, ‖w i‖ = 1) ∧ Measurable J ∧ Measurable σ ∧
      IsSign σ ∧ (∀ x, x ≠ 0 → J (-x) = J x) ∧ (∀ x, x ≠ 0 → σ (-x) = -σ x) ∧
      ∀ x, (1 - ε) * ‖x‖ ≤ σ x * inner ℝ (w (J x)) x := by
  classical
  obtain ⟨T, hTs, hTf, hTc⟩ := (isCompact_sphere (0 : EE N) 1).finite_cover_balls h0
  obtain ⟨M, w, hw⟩ : ∃ (M : ℕ) (w : Fin M → EE N), Set.range w = T := by
    have := hTf.fintype
    refine ⟨Fintype.card T, fun i => ((Fintype.equivFin T).symm i : EE N), ?_⟩
    ext x
    constructor
    · rintro ⟨i, rfl⟩; exact Subtype.coe_prop _
    · intro hx; exact ⟨Fintype.equivFin T ⟨x, hx⟩, by simp⟩
  have hwn : ∀ i, ‖w i‖ = 1 := by
    intro i
    have : w i ∈ T := hw ▸ ⟨i, rfl⟩
    simpa using hTs this
  have hcov : ∀ y : EE N, ‖y‖ = 1 → ∃ i, 1 - ε ≤ inner ℝ (w i) y := by
    intro y hy
    have h2 := hTc (show y ∈ Metric.sphere (0 : EE N) 1 by simpa using hy)
    simp only [Set.mem_iUnion, Metric.mem_ball] at h2
    obtain ⟨z, hz, hzy⟩ := h2
    rw [← hw] at hz
    obtain ⟨i, rfl⟩ := hz
    refine ⟨i, ?_⟩
    rw [dist_eq_norm] at hzy
    have h3 := norm_sub_sq_real y (w i)
    rw [hy, hwn, real_inner_comm] at h3
    nlinarith [norm_nonneg (y - w i)]
  have hM : 0 < M := by
    obtain ⟨i, _⟩ := hcov (EuclideanSpace.single ⟨0, hN⟩ 1) (by simp)
    exact i.pos
  let p : EE N → ℕ → Prop := fun x k => ∃ h : k < M, (1 - ε) * ‖x‖ ≤ |(inner ℝ (w ⟨k, h⟩) x : ℝ)|
  have hp : ∀ x, ∃ k, p x k := by
    intro x
    by_cases hx : x = 0
    · exact ⟨0, hM, by simp [hx]⟩
    · have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
      obtain ⟨i, hi⟩ := hcov (‖x‖⁻¹ • x) (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne'])
      refine ⟨i, i.2, ?_⟩
      rw [inner_smul_right, ← div_eq_inv_mul, le_div_iff₀ hxn] at hi
      exact hi.trans (le_abs_self _)
  have hpm : ∀ k, MeasurableSet {x | p x k} := by
    intro k
    by_cases h : k < M
    · have : {x | p x k} = {x | (1 - ε) * ‖x‖ ≤ |(inner ℝ (w ⟨k, h⟩) x : ℝ)|} := by
        ext x; simp [p, h]
      rw [this]
      exact measurableSet_le (by fun_prop) (by fun_prop)
    · have : {x | p x k} = ∅ := by ext x; simp [p, h]
      rw [this]; exact MeasurableSet.empty
  let J : EE N → Fin M := fun x => ⟨Nat.find (hp x), (Nat.find_spec (hp x)).1⟩
  have hJ : Measurable J := by
    have h2 := measurable_find hp hpm
    refine measurable_to_countable' fun i => ?_
    have : J ⁻¹' {i} = (fun x => Nat.find (hp x)) ⁻¹' {(i : ℕ)} := by
      ext x; simp [J, Fin.ext_iff]
    rw [this]
    exact h2 (measurableSet_singleton _)
  have hJs : ∀ x, (1 - ε) * ‖x‖ ≤ |(inner ℝ (w (J x)) x : ℝ)| := fun x => (Nat.find_spec (hp x)).2
  have hJn : ∀ x, J (-x) = J x := by
    intro x
    apply Fin.ext
    change Nat.find (hp (-x)) = Nat.find (hp x)
    refine Nat.find_congr' ?_
    intro k
    simp only [p, norm_neg, inner_neg_right, abs_neg]
  have hinner : Measurable (fun x => (inner ℝ (w (J x)) x : ℝ)) := by
    have : Measurable (fun x => w (J x)) := (measurable_of_countable w).comp hJ
    exact this.inner measurable_id
  let σ : EE N → ℝ := fun x => if 0 ≤ (inner ℝ (w (J x)) x : ℝ) then 1 else -1
  refine ⟨M, w, J, σ, hwn, hJ, ?_, ?_, fun x _ => hJn x, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_le measurable_const hinner) measurable_const measurable_const
  · intro x; by_cases h : 0 ≤ (inner ℝ (w (J x)) x : ℝ) <;> simp [σ, h]
  · intro x hx
    have h2 : 0 < |(inner ℝ (w (J x)) x : ℝ)| :=
      lt_of_lt_of_le (mul_pos (by linarith) (norm_pos_iff.2 hx)) (hJs x)
    have h3 : (inner ℝ (w (J x)) x : ℝ) ≠ 0 := abs_pos.1 h2
    simp only [σ, hJn, inner_neg_right]
    rcases lt_or_gt_of_ne h3 with h | h
    · simp [not_le.2 h, h.le]
    · simp [not_le.2 h, h.le]
  · intro x
    refine (hJs x).trans (le_of_eq ?_)
    by_cases h : 0 ≤ (inner ℝ (w (J x)) x : ℝ)
    · simp [σ, h, abs_of_nonneg h]
    · simp [σ, h, abs_of_neg (not_le.1 h)]

lemma key {K : ℝ} (hK0 : 0 < K) (hK : ∀ (M : ℕ) (A : Matrix (Fin M) (Fin M) ℝ), sdp A ≤ K * opt A) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c ∈ schemeCoeffs, (∀ m, 0 ≤ c m) ∧ HasSum c (1 / K) ∧ (1 - δ) * (1 / K) ≤ c 1 := by
  obtain ⟨v, hv0, hv⟩ := norm_lower
  obtain ⟨N, hN1⟩ := exists_nat_ge (2 * v / δ + 1)
  have hNr : (1 : ℝ) ≤ N := le_trans (by have : 0 ≤ 2 * v / δ := by positivity
                                         linarith) hN1
  have hN : 0 < N := by exact_mod_cast (lt_of_lt_of_le one_pos hNr)
  set ε : ℝ := min (δ / 4) (1 / 2) with hε
  have he0 : 0 < ε := lt_min (by positivity) (by norm_num)
  have he1 : ε < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have he2 : ε ≤ δ / 4 := min_le_left _ _
  obtain ⟨M, w, J, σ, hw, hJ, hσm, hσ, hJo, hσo, hclose⟩ := net hN he0 he1
  obtain ⟨ι, hι, p, x, y, hp, hp1, hx, hy, hxy⟩ := farkas w hw (hK M) hK0
  let U : Fin N → EE N → ℝ := fun k z => σ z * w (J z) k
  have hwk : ∀ k, Measurable (fun z => w (J z) k) := fun k => (measurable_of_countable (fun i => w i k)).comp hJ
  have hUm : ∀ k, Measurable (U k) := fun k => hσm.mul (hwk k)
  have hUb : ∀ k z, ‖U k z‖ ≤ 1 := by
    intro k z
    rw [Real.norm_eq_abs, abs_mul, abs_sign (hσ z), one_mul, ← Real.norm_eq_abs, ← hw (J z)]
    exact PiLp.norm_apply_le (w (J z)) k
  have hUL : ∀ k, MemLp (U k) 2 (gam N) := fun k =>
    MemLp.of_bound (hUm k).aestronglyMeasurable 1 (Filter.Eventually.of_forall (hUb k))
  have hUU : ∀ z z', ∑ k, U k z * U k z' = σ z * σ z' * inner ℝ (w (J z)) (w (J z')) := by
    intro z z'
    simp only [U, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  choose C hC0 hCs hC1 using fun k => M1' (U k) (hUL k)
  let c : ℕ → ℝ := fun m => (1 / K) * ∑ k, C k m
  have hKi : 0 < 1 / K := by positivity
  have hc0 : ∀ m, 0 ≤ c m := fun m => mul_nonneg hKi.le (Finset.sum_nonneg fun k _ => hC0 k m)
  have hUint : ∀ k t, Integrable (fun q : EE N × EE N => U k q.1 * U k (mix N t q)) ((gam N).prod (gam N)) := by
    intro k t
    refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun q => ?_)
    · exact (((hUm k).comp measurable_fst).mul ((hUm k).comp (continuous_mix N t).measurable)).aestronglyMeasurable
    · rw [norm_mul]
      exact mul_le_one₀ (hUb _ _) (norm_nonneg _) (hUb _ _)
  have hcs : ∀ t ∈ Set.Icc (-1 : ℝ) 1, HasSum (fun m => c m * t ^ m)
      (∫ q, (1 / K) * (σ q.1 * σ (mix N t q) * inner ℝ (w (J q.1)) (w (J (mix N t q)))) ∂((gam N).prod (gam N))) := by
    intro t ht
    have h1 := (hasSum_sum (s := Finset.univ) fun k (_ : k ∈ Finset.univ) => hCs k t ht).mul_left (1 / K)
    rw [← integral_finsetSum _ (fun k _ => hUint k t), ← integral_const_mul] at h1
    simp_rw [hUU] at h1
    refine h1.congr_fun fun m => ?_
    simp only [c]; rw [mul_assoc, Finset.sum_mul]
  have hone : HasSum c (1 / K) := by
    have h := hcs 1 (by constructor <;> norm_num)
    simp only [one_pow, mul_one] at h
    have e : ∀ q : EE N × EE N, (1 / K) * (σ q.1 * σ (mix N 1 q) * inner ℝ (w (J q.1)) (w (J (mix N 1 q)))) = 1 / K := by
      intro q
      have : mix N 1 q = q.1 := by simp [mix]
      rw [this, real_inner_self_eq_norm_sq, hw]
      rcases hσ q.1 with h | h <;> simp [h]
    simp_rw [e] at h
    simpa using h
  have hsum : Summable (fun m => |c m|) := by
    simp_rw [abs_of_nonneg (hc0 _)]; exact hone.summable
  let _ : MeasurableSpace ι := ⊤
  have : DiscreteMeasurableSpace ι := ⟨fun _ => trivial⟩
  let P : Measure ι := ∑ s, ENNReal.ofReal (p s) • Measure.dirac s
  have hP : IsProbabilityMeasure P := by
    constructor
    simp only [P, Measure.coe_finsetSum, Finset.sum_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun s _ => hp s, hp1, ENNReal.ofReal_one]
  let f : ι → EE N → ℝ := fun s z => σ z * x s (J z)
  let g : ι → EE N → ℝ := fun s z => σ z * y s (J z)
  have hfs : ∀ s z, f s z = 1 ∨ f s z = -1 := by
    intro s z; rcases hσ z with h | h <;> rcases hx s (J z) with h' | h' <;> simp [f, h, h']
  have hgs : ∀ s z, g s z = 1 ∨ g s z = -1 := by
    intro s z; rcases hσ z with h | h <;> rcases hy s (J z) with h' | h' <;> simp [g, h, h']
  have hfm : Measurable (Function.uncurry f) := by
    have h1 : Measurable (fun r : ι × Fin M => x r.1 r.2) := measurable_of_countable _
    have h2 : Measurable (fun q : ι × EE N => (q.1, J q.2)) := measurable_fst.prodMk (hJ.comp measurable_snd)
    exact (hσm.comp measurable_snd).mul (h1.comp h2)
  have hgm : Measurable (Function.uncurry g) := by
    have h1 : Measurable (fun r : ι × Fin M => y r.1 r.2) := measurable_of_countable _
    have h2 : Measurable (fun q : ι × EE N => (q.1, J q.2)) := measurable_fst.prodMk (hJ.comp measurable_snd)
    exact (hσm.comp measurable_snd).mul (h1.comp h2)
  have hker : ∀ t, kernel P f g t = ∫ q, (1 / K) * (σ q.1 * σ (mix N t q) * inner ℝ (w (J q.1)) (w (J (mix N t q)))) ∂((gam N).prod (gam N)) := by
    intro t
    have hint : ∀ s, Integrable (fun q : EE N × EE N => f s q.1 * g s (mix N t q)) ((gam N).prod (gam N)) := by
      intro s
      refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun q => ?_)
      · have h1 : Measurable (f s) := hfm.comp measurable_prodMk_left
        have h2 : Measurable (g s) := hgm.comp measurable_prodMk_left
        exact ((h1.comp measurable_fst).mul (h2.comp (continuous_mix N t).measurable)).aestronglyMeasurable
      · rw [Real.norm_eq_abs, abs_mul, abs_sign (hfs _ _), abs_sign (hgs _ _), one_mul]
    have e1 : kernel P f g t = ∑ s, p s * ∫ q, f s q.1 * g s (mix N t q) ∂((gam N).prod (gam N)) := by
      unfold kernel
      rw [integral_finsetSum_measure fun s _ => (Integrable.of_finite (μ := Measure.dirac s)).smul_measure ENNReal.ofReal_ne_top]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hp s), smul_eq_mul, integral_prod _ (hint s)]
      rfl
    rw [e1]
    simp_rw [← integral_const_mul]
    rw [← integral_finsetSum _ fun s _ => (hint s).const_mul _]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
    simp only [f, g]
    have h2 := hxy (J q.1) (J (mix N t q))
    have h3 : ∑ s, p s * (σ q.1 * x s (J q.1) * (σ (mix N t q) * y s (J (mix N t q))))
        = σ q.1 * σ (mix N t q) * ∑ s, p s * (x s (J q.1) * y s (J (mix N t q))) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s _ => ?_; ring
    rw [h3, h2]; ring
  refine ⟨c, ⟨N, ι, inferInstance, P, f, g, hN, hP, hfm, hgm, hfs, hgs, ?_, ?_, hsum, fun t ht => ?_⟩, hc0, hone, ?_⟩
  · intro s z hz; simp only [f, hσo z hz, hJo z hz]; ring
  · intro s z hz; simp only [g, hσo z hz, hJo z hz]; ring
  · rw [hker t]; exact hcs t ht
  · let e : Fin N → EE N := fun k => EuclideanSpace.single k 1
    have hex : ∀ k (z : EE N), (inner ℝ (e k) z : ℝ) = z k := by
      intro k z; simp [e, EuclideanSpace.inner_single_left]
    let a : Fin N → ℝ := fun k => ∫ z, U k z * inner ℝ (e k) z ∂(gam N)
    have ha : ∀ k, a k ^ 2 ≤ C k 1 := by
      intro k
      have := hC1 k (e k)
      have h2 : ‖e k‖ = 1 := by simp [e]
      rwa [h2, one_pow, one_mul] at this
    have hint : ∀ k, Integrable (fun z => U k z * inner ℝ (e k) z) (gam N) := fun k => (hUL k).integrable_mul (memLp_lin (e k))
    have hsa : ∑ k, a k = ∫ z, σ z * inner ℝ (w (J z)) z ∂(gam N) := by
      simp only [a]
      rw [← integral_finsetSum _ fun k _ => hint k]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [hex, U, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    have hlow : (1 - ε) * (√N * (1 - v / (2 * N))) ≤ ∑ k, a k := by
      calc (1 - ε) * (√N * (1 - v / (2 * N))) ≤ (1 - ε) * ∫ z, ‖z‖ ∂(gam N) :=
            mul_le_mul_of_nonneg_left (hv N hN) (by linarith)
        _ = ∫ z, (1 - ε) * ‖z‖ ∂(gam N) := (integral_const_mul _ _).symm
        _ ≤ ∫ z, σ z * inner ℝ (w (J z)) z ∂(gam N) := by
            refine integral_mono (IsGaussian.integrable_id.norm.const_mul _) ?_ hclose
            have h1 : Integrable (fun z => ∑ k, U k z * inner ℝ (e k) z) (gam N) := integrable_finsetSum _ fun k _ => hint k
            refine h1.congr (Filter.Eventually.of_forall fun z => ?_)
            simp only [hex, U, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
        _ = _ := hsa.symm
    have hcard : (∑ k, a k) ^ 2 ≤ N * ∑ k, a k ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N))) (f := a)
      simpa using this
    have hb : v / (2 * N) ≤ δ / 4 := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : 2 * v / δ ≤ N := by linarith
      rw [div_le_iff₀ hδ] at h1
      nlinarith
    have hb0 : 0 ≤ v / (2 * N) := by positivity
    set b := v / (2 * N) with hbdef
    have hNN : √(N : ℝ) ^ 2 = N := Real.sq_sqrt (by positivity)
    have hCge : 1 - δ ≤ ∑ k, C k 1 := by
      rcases le_or_gt (1 - δ) 0 with h | h
      · exact h.trans (Finset.sum_nonneg fun k _ => hC0 k 1)
      have hb1 : 0 ≤ 1 - b := by linarith
      have h1 : 0 ≤ (1 - ε) * (√N * (1 - b)) := by
        have : 0 ≤ 1 - ε := by linarith
        positivity
      have h2 : ((1 - ε) * (√N * (1 - b))) ^ 2 ≤ (∑ k, a k) ^ 2 := pow_le_pow_left₀ h1 hlow 2
      have h3 : ((1 - ε) * (√N * (1 - b))) ^ 2 = N * ((1 - ε) ^ 2 * (1 - b) ^ 2) := by
        rw [mul_pow, mul_pow, hNN]; ring
      have h4 : (1 - ε) ^ 2 * (1 - b) ^ 2 ≤ ∑ k, a k ^ 2 := by
        have : (N : ℝ) * ((1 - ε) ^ 2 * (1 - b) ^ 2) ≤ N * ∑ k, a k ^ 2 := by rw [← h3]; exact h2.trans hcard
        exact le_of_mul_le_mul_left this (by linarith)
      have h5 : ∑ k, a k ^ 2 ≤ ∑ k, C k 1 := Finset.sum_le_sum fun k _ => ha k
      have h6 : 1 - δ ≤ (1 - ε) ^ 2 * (1 - b) ^ 2 := by
        have i1 : 1 - 2 * ε ≤ (1 - ε) ^ 2 := by nlinarith
        have i2 : 1 - 2 * b ≤ (1 - b) ^ 2 := by nlinarith
        have i3 : 0 ≤ 1 - 2 * ε := by linarith
        have i4 : 0 ≤ 1 - 2 * b := by linarith
        calc 1 - δ ≤ (1 - 2 * ε) * (1 - 2 * b) := by nlinarith
          _ ≤ (1 - ε) ^ 2 * (1 - b) ^ 2 := mul_le_mul i1 i2 i4 (by positivity)
      linarith
    calc (1 - δ) * (1 / K) = (1 / K) * (1 - δ) := mul_comm _ _
      _ ≤ (1 / K) * ∑ k, C k 1 := mul_le_mul_of_nonneg_left hCge hKi.le

/-! ### Assembly -/

lemma inj3 : Function.Injective (fun k : ℕ => 2 * k + 3) := fun a b h => by simpa using h

lemma value_ge {c : ℕ → ℝ} {T : ℝ} (h0 : ∀ m, 0 ≤ c m) (hT : HasSum c T) :
    2 * c 1 - T ≤ c 1 - ∑' k : ℕ, |c (2 * k + 3)| := by
  have h1 := hT.update 1 0
  have h2 : ∀ m, 0 ≤ Function.update c 1 0 m := by
    intro m; by_cases h : m = 1
    · subst h; simp
    · rw [Function.update_of_ne h]; exact h0 m
  have h3 := tsum_comp_le_tsum_of_inj h1.summable h2 inj3
  rw [h1.tsum_eq] at h3
  have h4 : ∀ k : ℕ, |c (2 * k + 3)| = (Function.update c 1 0 ∘ fun k : ℕ => 2 * k + 3) k := by
    intro k
    rw [Function.comp_apply, Function.update_of_ne (by omega), abs_of_nonneg (h0 _)]
  simp_rw [h4]
  linarith

lemma pairing_ge {c q : ℕ → ℝ} {T : ℝ} (h0 : ∀ m, 0 ≤ c m) (hT : HasSum c T) (hq : q ∈ multipliers) :
    2 * c 1 - T ≤ ∑' m : ℕ, c m * q m := by
  have hs : Summable (fun m => c m * q m) := by
    refine hT.summable.of_norm_bounded fun m => ?_
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (h0 m)]
    exact mul_le_of_le_one_right (h0 m) (hq.2.1 m)
  have h1 := hs.hasSum.add hT
  have h2 := le_hasSum h1 1 (fun m _ => by
    have := (abs_le.1 (hq.2.1 m)).1
    nlinarith [h0 m])
  rw [hq.1] at h2
  linarith

lemma sdp_zero_le {m n : ℕ} : sdp (0 : Matrix (Fin m) (Fin n) ℝ) ≤ 0 := by
  refine sdp_le_of _ fun d u v _ _ => by simp

lemma ratios_bdd : BddAbove ratios := by
  obtain ⟨c, hc, h0, h1, h2⟩ := sign_scheme
  have hg := scheme_good hc
  have hv := value_ge h0 h1
  set val := c 1 - ∑' k : ℕ, |c (2 * k + 3)| with hval
  have hpos : 0 < val := by linarith
  refine ⟨1 / val, ?_⟩
  rintro r ⟨m, n, A, hA, rfl⟩
  have h3 := good_value hg A
  rw [← hval] at h3
  rw [div_le_div_iff₀ (opt_pos hA) hpos]
  linarith

lemma KG_pos : 0 < KG := by
  let A : Matrix (Fin 1) (Fin 1) ℝ := fun _ _ => 1
  have hA : A ≠ 0 := by
    intro h; have := congrFun (congrFun h 0) 0; simp [A] at this
  have h1 := le_sdp A (u := fun _ => EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) (v := fun _ => EuclideanSpace.single (0 : Fin 1) (1 : ℝ))
    (by simp) (by simp)
  have h2 : 0 < sdp A := by
    simp [A] at h1; linarith
  exact lt_of_lt_of_le (div_pos h2 (opt_pos hA)) (le_csSup ratios_bdd ⟨1, 1, A, hA, rfl⟩)

lemma sdp_le_KG {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : sdp A ≤ KG * opt A := by
  by_cases hA : A = 0
  · subst hA
    exact sdp_zero_le.trans (mul_nonneg KG_pos.le (opt_nonneg _))
  · have := le_csSup ratios_bdd ⟨m, n, A, hA, rfl⟩
    rwa [div_le_iff₀ (opt_pos hA)] at this

lemma good_le {c : ℕ → ℝ} (h : Good c) : c 1 - ∑' k : ℕ, |c (2 * k + 3)| ≤ 1 / KG := by
  set val := c 1 - ∑' k : ℕ, |c (2 * k + 3)| with hval
  have hK := KG_pos
  rcases le_or_gt val 0 with h0 | h0
  · exact h0.trans (by positivity)
  have h1 : KG ≤ 1 / val := by
    refine csSup_le ?_ ?_
    · by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      have : KG = 0 := by rw [KG, hne, Real.sSup_empty]
      linarith
    · rintro r ⟨m, n, A, hA, rfl⟩
      have h3 := good_value h A
      rw [← hval] at h3
      rw [div_le_div_iff₀ (opt_pos hA) h0]
      linarith
  rw [le_div_iff₀ h0] at h1
  rw [le_div_iff₀ hK]; linarith

noncomputable abbrev L1 := lp (fun _ : ℕ => ℝ) 1

lemma L1_summable (x : L1) : Summable (fun m => |x m|) := by
  have := (memℓp_gen_iff (p := 1) (by simp)).1 (lp.memℓp x)
  simpa using this

lemma L1_norm (x : L1) : ‖x‖ = ∑' m, |x m| := by
  rw [lp.norm_eq_tsum_rpow (by simp)]; simp

noncomputable def tail (x : L1) : ℝ := ∑' k : ℕ, |x (2 * k + 3)|

lemma tail_summable (x : L1) : Summable (fun k : ℕ => |x (2 * k + 3)|) :=
  (L1_summable x).comp_injective inj3

lemma tail_continuous : Continuous tail := by
  have : LipschitzWith 1 tail := by
    refine LipschitzWith.of_le_add fun x y => ?_
    rw [dist_eq_norm, L1_norm]
    have h1 : ∑' k : ℕ, |(x - y : L1) (2 * k + 3)| ≤ ∑' m, |(x - y : L1) m| :=
      tsum_comp_le_tsum_of_inj (L1_summable (x - y)) (fun _ => abs_nonneg _) inj3
    refine le_trans ?_ (add_le_add_right h1 _)
    unfold tail
    rw [← (tail_summable y).tsum_add (tail_summable (x - y))]
    refine Summable.tsum_le_tsum (fun k => ?_) (tail_summable x) ((tail_summable y).add (tail_summable (x - y)))
    have : x (2 * k + 3) = y (2 * k + 3) + (x - y : L1) (2 * k + 3) := by
      rw [lp.coeFn_sub, Pi.sub_apply]; ring
    rw [this]; exact abs_add_le _ _
  exact this.continuous

lemma eval_continuous (m : ℕ) : Continuous (fun x : L1 => x m) :=
  (lp.lipschitzWith_one_eval (E := fun _ : ℕ => ℝ) 1 m).continuous

lemma tail_pair_le (α ξ : ℝ) (m : ℕ) :
    tail (α • lp.single 1 1 (1 : ℝ) + ξ • lp.single 1 m (1 : ℝ) : L1) ≤ |ξ| := by
  have h1 : ∀ k : ℕ, |(α • lp.single 1 1 (1 : ℝ) + ξ • lp.single 1 m (1 : ℝ) : L1) (2 * k + 3)|
      = ((fun j => if j = m then |ξ| else 0) ∘ fun k : ℕ => 2 * k + 3) k := by
    intro k
    have h2 : (1 : ℕ) ≠ 2 * k + 3 := by omega
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, lp.single_apply, smul_eq_mul, Function.comp_apply]
    by_cases h : 2 * k + 3 = m
    · subst h; simp [h2]
    · simp [h, Pi.single_apply]
  unfold tail
  simp_rw [h1]
  refine (tsum_comp_le_tsum_of_inj (hasSum_ite_eq m |ξ|).summable (fun j => ?_) inj3).trans (le_of_eq (tsum_ite_eq m (fun _ => |ξ|)))
  by_cases h : j = m <;> simp [h]

lemma tail_pair_even (α ξ : ℝ) (m : ℕ) :
    tail (α • lp.single 1 1 (1 : ℝ) + ξ • lp.single 1 (2 * m) (1 : ℝ) : L1) = 0 := by
  unfold tail
  rw [← tsum_zero (α := ℝ) (β := ℕ)]
  refine tsum_congr fun k => ?_
  have h2 : 2 * k + 3 ≠ 1 := by omega
  have h3 : 2 * k + 3 ≠ 2 * m := by omega
  simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, lp.single_apply, smul_eq_mul]
  simp [h2, h3]

lemma exists_multiplier : ∃ q ∈ multipliers, ∀ c, Good c → ∑' m : ℕ, c m * q m ≤ 1 / KG := by
  have hK := KG_pos
  set κ : ℝ := 1 / KG with hκ
  have hκ0 : 0 < κ := by positivity
  let D : Set L1 := {x | κ < x 1 - tail x}
  let G : Set L1 := {x | Good (x : ℕ → ℝ)}
  have hDo : IsOpen D := isOpen_lt continuous_const ((eval_continuous 1).sub tail_continuous)
  have hDc : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    have hx' : κ < x 1 - tail x := hx
    have hy' : κ < y 1 - tail y := hy
    change κ < (a • x + b • y : L1) 1 - tail (a • x + b • y)
    have h1 : tail (a • x + b • y) ≤ a * tail x + b * tail y := by
      unfold tail
      rw [← tsum_mul_left, ← tsum_mul_left, ← ((tail_summable x).mul_left a).tsum_add ((tail_summable y).mul_left b)]
      refine Summable.tsum_le_tsum (fun k => ?_) (tail_summable _) (((tail_summable x).mul_left a).add ((tail_summable y).mul_left b))
      simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    have h2 : (a • x + b • y : L1) 1 = a * x 1 + b * y 1 := rfl
    rw [h2]
    have h3 : κ = a * κ + b * κ := by rw [← add_mul, hab, one_mul]
    rcases ha.lt_or_eq with h | h
    · nlinarith [mul_lt_mul_of_pos_left hx' h, mul_le_mul_of_nonneg_left hy'.le hb]
    · subst h
      have hb1 : b = 1 := by linarith
      subst hb1
      linarith
  have hGc : Convex ℝ G := by
    intro x hx y hy a b ha hb hab
    exact good_convex hx hy ha hb hab
  have hdisj : Disjoint D G := by
    rw [Set.disjoint_left]
    intro x hx hg
    have h1 : κ < x 1 - tail x := hx
    have h2 := good_le hg
    unfold tail at h1
    linarith
  obtain ⟨φ, s, hφ1, hφ2⟩ := geometric_hahn_banach_open hDc hDo hGc hdisj
  let e : ℕ → L1 := fun m => lp.single 1 m (1 : ℝ)
  let g : ℕ → ℝ := fun m => φ (e m)
  have hs0 : s ≤ 0 := by
    have := hφ2 0 (show Good ((0 : L1) : ℕ → ℝ) from good_zero)
    simpa using this
  have he1 : ∀ m, m ≠ 1 → (e m) 1 = 0 := by
    intro m hm; simp [e, lp.single_apply, Pi.single_apply, Ne.symm hm]
  have he11 : (e 1) 1 = 1 := by simp [e]
  have hpair : ∀ (α ξ : ℝ) (m : ℕ), m ≠ 1 → κ + |ξ| < α → α * g 1 + ξ * g m < s := by
    intro α ξ m hm h
    have h1 : (α • e 1 + ξ • e m) ∈ D := by
      change κ < (α • e 1 + ξ • e m : L1) 1 - tail (α • e 1 + ξ • e m)
      have h2 : (α • e 1 + ξ • e m : L1) 1 = α * (e 1) 1 + ξ * (e m) 1 := rfl
      rw [h2, he11, he1 m hm]
      have := tail_pair_le α ξ m
      simp only [e]; linarith
    have := hφ1 _ h1
    simpa [g] using this
  have hpairE : ∀ (α ξ : ℝ) (m : ℕ), κ < α → α * g 1 + ξ * g (2 * m) < s := by
    intro α ξ m h
    have h1 : (α • e 1 + ξ • e (2 * m)) ∈ D := by
      change κ < (α • e 1 + ξ • e (2 * m) : L1) 1 - tail (α • e 1 + ξ • e (2 * m))
      have h2 : (α • e 1 + ξ • e (2 * m) : L1) 1 = α * (e 1) 1 + ξ * (e (2 * m)) 1 := rfl
      rw [h2, he11, he1 (2 * m) (by omega)]
      have := tail_pair_even α ξ m
      simp only [e]; linarith
    have := hφ1 _ h1
    simpa [g] using this
  have hg1 : g 1 < 0 := by
    have := hpair (κ + 1) 0 0 (by norm_num) (by simp)
    nlinarith
  have hs1 : κ * g 1 ≤ s := by
    refine le_of_forall_pos_lt_add fun η hη => ?_
    have := hpair (κ + η / (-g 1)) 0 0 (by norm_num) (by
      have : 0 < η / (-g 1) := div_pos hη (by linarith)
      simpa using this)
    have h2 : η / (-g 1) * g 1 = -η := by
      have : g 1 ≠ 0 := hg1.ne
      field_simp
    nlinarith
  have hgm : ∀ m, |g m| ≤ -g 1 := by
    intro m
    by_cases hm : m = 1
    · subst hm; rw [abs_of_neg hg1]
    by_contra hcon
    push Not at hcon
    set gap := |g m| + g 1 with hgap
    have hgap0 : 0 < gap := by linarith
    have key : ∀ L : ℝ, 0 < L → (κ + 1 + L) * g 1 + L * |g m| < 0 := by
      intro L hL
      rcases le_or_gt 0 (g m) with h | h
      · have := hpair (κ + 1 + L) L m hm (by rw [abs_of_pos hL]; linarith)
        rw [abs_of_nonneg h]; linarith
      · have := hpair (κ + 1 + L) (-L) m hm (by rw [abs_neg, abs_of_pos hL]; linarith)
        rw [abs_of_neg h]; linarith
    have h1 := key ((κ + 1) * (-g 1) / gap) (div_pos (mul_pos (by linarith) (by linarith)) hgap0)
    have h2 : (κ + 1) * (-g 1) / gap * gap = (κ + 1) * (-g 1) := div_mul_cancel₀ _ hgap0.ne'
    have h3 : (κ + 1 + (κ + 1) * (-g 1) / gap) * g 1 + (κ + 1) * (-g 1) / gap * |g m|
        = (κ + 1) * g 1 + (κ + 1) * (-g 1) / gap * gap := by rw [hgap]; ring
    rw [h3, h2] at h1
    linarith
  have hgE : ∀ m, g (2 * m) = 0 := by
    intro m
    by_contra hne
    have h1 := hpairE (κ + 1) (-(κ + 1) * g 1 / g (2 * m)) m (by linarith)
    rw [div_mul_cancel₀ _ hne] at h1
    linarith
  refine ⟨fun m => g m / g 1, ⟨div_self hg1.ne, fun m => ?_, fun m => by simp [hgE]⟩, fun c hc => ?_⟩
  · rw [abs_div, abs_of_neg hg1, div_le_one (by linarith)]; exact hgm m
  · let x : L1 := ⟨c, memℓp_gen (by simpa using hc.1)⟩
    have h1 : s ≤ φ x := hφ2 x hc
    have h2 : HasSum (fun m => c m * g m) (φ x) := by
      have h3 := φ.hasSum (lp.hasSum_single (E := fun _ : ℕ => ℝ) (p := 1) ENNReal.one_ne_top x)
      refine h3.congr_fun fun m => ?_
      have h4 : (lp.single 1 m (x m) : L1) = c m • e m := by
        simp only [e]
        rw [← lp.single_smul]
        simp [x]
      rw [h4, map_smul]; rfl
    have h5 := h2.div_const (g 1)
    have h6 : (fun m => c m * g m / g 1) = fun m => c m * (g m / g 1) := by funext m; ring
    rw [h6] at h5
    rw [h5.tsum_eq, div_le_iff_of_neg hg1]
    linarith

theorem final : BddAbove ratios ∧ 0 < KG ∧
    IsLUB {r : ℝ | ∃ c ∈ schemeCoeffs, r = c 1 - ∑' k : ℕ, |c (2 * k + 3)|} (1 / KG) ∧
    IsLeast {v : ℝ | ∃ q ∈ multipliers, IsLUB {r : ℝ | ∃ c ∈ schemeCoeffs, r = ∑' m : ℕ, c m * q m} v}
      (1 / KG) := by
  have hK := KG_pos
  have hκ0 : 0 < 1 / KG := by positivity
  have hkey : ∀ η : ℝ, 0 < η → ∃ c ∈ schemeCoeffs, (∀ m, 0 ≤ c m) ∧ HasSum c (1 / KG) ∧ 1 / KG - η ≤ 2 * c 1 - 1 / KG := by
    intro η hη
    obtain ⟨c, hc, h0, h1, h2⟩ := key hK (fun M A => sdp_le_KG A) (δ := η * KG / 2) (by positivity)
    refine ⟨c, hc, h0, h1, ?_⟩
    have h3 : (1 - η * KG / 2) * (1 / KG) = 1 / KG - η / 2 := by field_simp
    rw [h3] at h2
    linarith
  have hlow : ∀ q ∈ multipliers, ∀ b, b ∈ upperBounds {r : ℝ | ∃ c ∈ schemeCoeffs, r = ∑' m : ℕ, c m * q m} → 1 / KG ≤ b := by
    intro q hq b hb
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨c, hc, h0, h1, h2⟩ := hkey η hη
    have h3 := pairing_ge h0 h1 hq
    have h4 := hb ⟨c, hc, rfl⟩
    linarith
  refine ⟨ratios_bdd, hK, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro r ⟨c, hc, rfl⟩
    exact good_le (scheme_good hc)
  · intro b hb
    refine le_of_forall_pos_le_add fun η hη => ?_
    obtain ⟨c, hc, h0, h1, h2⟩ := hkey η hη
    have h3 := value_ge h0 h1
    have h4 := hb ⟨c, hc, rfl⟩
    linarith
  · obtain ⟨q, hq, hq2⟩ := exists_multiplier
    refine ⟨q, hq, ?_, fun b hb => hlow q hq b hb⟩
    rintro r ⟨c, hc, rfl⟩
    exact hq2 c (scheme_good hc)
  · rintro v ⟨q, hq, hv⟩
    exact hlow q hq v hv.1

end OMA.GrothendieckDuality

theorem OMA.solution : type_of% @OMA.S_aist_real_grothendieck_constant_c2.main :=
  OMA.GrothendieckDuality.final
