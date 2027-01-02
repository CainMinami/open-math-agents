import OMAStatements.S_arxiv_2608_24702_c2

open OMA.S_arxiv_2608_24702_c2

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal RealInnerProductSpace

namespace OMA.P_arxiv_2608_24702_c2

noncomputable def cg (q : ℝ≥0∞) : ℝ≥0 := (eLpNorm (id : ℝ → ℝ) q (gaussianReal 0 1)).toNNReal

lemma gauss_moment (q : ℝ≥0∞) (hq : q ≠ ⊤) (v : ℝ) (hv : 0 ≤ v) :
    eLpNorm (id : ℝ → ℝ) q (gaussianReal 0 v.toNNReal) = cg q * ENNReal.ofReal (Real.sqrt v) := by
  have h1 : gaussianReal 0 v.toNNReal = (gaussianReal 0 1).map (Real.sqrt v * ·) := by
    rw [gaussianReal_map_const_mul]
    congr 1
    · simp
    · ext
      simp [Real.sq_sqrt hv, Real.coe_toNNReal _ hv]
  rw [h1, eLpNorm_map_measure (by fun_prop) (by fun_prop)]
  have h2 : ((id : ℝ → ℝ) ∘ (Real.sqrt v * ·)) = Real.sqrt v • (id : ℝ → ℝ) := by
    ext x; simp
  rw [h2, eLpNorm_const_smul, cg, ENNReal.coe_toNNReal (memLp_id_gaussianReal' q hq).2.ne,
    mul_comm, Real.enorm_eq_ofReal (Real.sqrt_nonneg v)]

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def GB (μ : Measure E) (b : Fin n → E) : Prop :=
  ∀ l : E →L[ℝ] ℝ, μ.map l = gaussianReal 0 (∑ i, l (b i) ^ 2).toNNReal

noncomputable def Tm (b : Fin n → E) : (E →L[ℝ] V) →L[ℝ] PiLp 2 (fun _ : Fin n => V) :=
  ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => V)).symm :
    (Fin n → V) →L[ℝ] PiLp 2 (fun _ : Fin n => V)).comp
  (ContinuousLinearMap.pi (fun i => ContinuousLinearMap.apply ℝ V (b i)))

lemma Tm_apply (b : Fin n → E) (L : E →L[ℝ] V) (i : Fin n) : Tm b L i = L (b i) := rfl

lemma Tm_norm (b : Fin n → E) (L : E →L[ℝ] V) : ‖Tm b L‖ ^ 2 = ∑ i, ‖L (b i)‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; rfl

variable {μ : Measure E} {b : Fin n → E}

lemma GB.scalar (h : GB μ b) (q : ℝ≥0∞) (hq : q ≠ ⊤) (l : E →L[ℝ] ℝ) :
    eLpNorm l q μ = cg q * ENNReal.ofReal (Real.sqrt (∑ i, l (b i) ^ 2)) := by
  rw [← gauss_moment q hq _ (Finset.sum_nonneg fun i _ => sq_nonneg _), ← h l,
    eLpNorm_map_measure (by fun_prop) (by fun_prop)]
  rfl

lemma GB.sq (h : GB μ b) (l : E →L[ℝ] ℝ) : ∫ y, l y ^ 2 ∂μ = ∑ i, l (b i) ^ 2 := by
  have h0 : ∫ y, l y ^ 2 ∂μ = ∫ x, x ^ 2 ∂(μ.map l) := by
    rw [integral_map (by fun_prop) (by fun_prop)]
  have h1 := variance_of_integral_eq_zero (μ := gaussianReal 0 (∑ i, l (b i) ^ 2).toNNReal)
    (X := fun x : ℝ => x) (by fun_prop) integral_id_gaussianReal
  rw [variance_fun_id_gaussianReal] at h1
  rw [h0, h l, ← h1, Real.coe_toNNReal _ (Finset.sum_nonneg fun i _ => sq_nonneg _)]

lemma GB.prob (h : GB μ b) : IsProbabilityMeasure μ := by
  have h1 := h 0
  have h2 : IsProbabilityMeasure (μ.map (0 : E →L[ℝ] ℝ)) := by rw [h1]; infer_instance
  constructor
  have h3 := h2.measure_univ
  rwa [Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ] at h3

lemma GB.gaussian (h : GB μ b) : IsGaussian μ := by
  constructor
  intro l
  have := h.prob
  have h1 : ∫ y, l y ∂μ = 0 := by
    have h0 : ∫ y, l y ∂μ = ∫ x, x ∂(μ.map l) := by
      rw [integral_map (by fun_prop) (by fun_prop)]
    rw [h0, h l, integral_id_gaussianReal]
  have h2 : Var[l; μ] = ∑ i, l (b i) ^ 2 := by
    rw [variance_of_integral_eq_zero (by fun_prop) h1, h.sq]
  rw [h l, h2]; congr 1; exact h1.symm

lemma GB.rot (h : GB μ b) (θ : ℝ) : MeasurePreserving
    (fun z : E × E => (Real.cos θ • z.1 + Real.sin θ • z.2, -Real.sin θ • z.1 + Real.cos θ • z.2))
    (μ.prod μ) (μ.prod μ) := by
  have := h.gaussian
  refine ⟨by fun_prop, ?_⟩
  refine Eq.trans ?_ (IsGaussian.map_rotation_eq_self_of_forall_strongDual_eq_zero (μ := μ) ?_ θ)
  · rfl
  · intro l
    have h0 : ∫ y, l y ∂μ = ∫ x, x ∂(μ.map l) := by
      rw [integral_map (by fun_prop) (by fun_prop)]
    rw [h0, h l, integral_id_gaussianReal]

/-- finitely many coordinates of a finite rank map -/
lemma coords (L : E →L[ℝ] V) : ∃ (d : ℕ) (l : Fin d → (E →L[ℝ] ℝ)),
    ∀ y, ‖L y‖ ^ 2 = ∑ a, l a y ^ 2 := by
  let S := LinearMap.range (L : E →ₗ[ℝ] V)
  have : FiniteDimensional ℝ S := inferInstance
  let e := stdOrthonormalBasis ℝ S
  refine ⟨_, fun a => (innerSL ℝ ((e a : S) : V)).comp L, fun y => ?_⟩
  have h1 := e.sum_sq_inner_right ⟨L y, LinearMap.mem_range_self (L : E →ₗ[ℝ] V) y⟩
  have h2 : ‖(⟨L y, LinearMap.mem_range_self (L : E →ₗ[ℝ] V) y⟩ : S)‖ = ‖L y‖ := rfl
  rw [← h2, ← h1]
  rfl

lemma GB.sqV (h : GB μ b) (L : E →L[ℝ] V) (hi : ∀ l : E →L[ℝ] ℝ, Integrable (fun y => l y ^ 2) μ) :
    ∫ y, ‖L y‖ ^ 2 ∂μ = ‖Tm b L‖ ^ 2 := by
  obtain ⟨d, l, hl⟩ := coords L
  simp_rw [Tm_norm, hl]
  rw [integral_finsetSum _ (fun a _ => hi (l a)), Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => h.sq (l a)

lemma GB.upper2 (h : GB μ b) (r : ℝ≥0∞) (hr : 1 ≤ r) (hr' : r ≠ ⊤) (L : E →L[ℝ] V) :
    eLpNorm L (r * 2) μ ≤ cg (r * 2) * ‖Tm b L‖ₑ := by
  obtain ⟨d, l, hl⟩ := coords L
  have h2t : r * 2 ≠ ⊤ := ENNReal.mul_ne_top hr' (by simp)
  have e2 : ENNReal.ofReal (2 : ℝ) = 2 := by simp
  have key : eLpNorm L (r * 2) μ ^ (2 : ℝ) ≤ (cg (r * 2) * ‖Tm b L‖ₑ) ^ (2 : ℝ) := by
    have h1 := eLpNorm_norm_rpow (μ := μ) (p := r) (L : E → V) (q := 2) (by norm_num)
    rw [e2] at h1
    rw [← h1]
    have h3 : (fun x => ‖L x‖ ^ (2 : ℝ)) = ∑ a, fun x => ‖l a x‖ ^ (2 : ℝ) := by
      ext x
      simp only [Finset.sum_apply, Real.rpow_two, Real.norm_eq_abs, sq_abs]
      exact hl x
    rw [h3]
    refine (eLpNorm_sum_le (fun a _ => ((l a).continuous.norm.rpow_const
      (fun _ => Or.inr (by norm_num))).aestronglyMeasurable) hr).trans ?_
    have h4 : ∀ a, eLpNorm (fun x => ‖l a x‖ ^ (2 : ℝ)) r μ
        = (cg (r * 2) : ℝ≥0∞) ^ (2 : ℝ) * ENNReal.ofReal (∑ i, l a (b i) ^ 2) := by
      intro a
      have h5 := eLpNorm_norm_rpow (μ := μ) (p := r) (l a : E → ℝ) (q := 2) (by norm_num)
      rw [e2] at h5
      rw [h5, h.scalar _ h2t, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
        ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num), Real.rpow_two,
        Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    simp_rw [h4]
    rw [← Finset.mul_sum, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
      ← ENNReal.ofReal_sum_of_nonneg (fun a _ => Finset.sum_nonneg fun i _ => sq_nonneg _)]
    gcongr
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num), Real.rpow_two,
      Tm_norm, Finset.sum_comm]
    simp_rw [hl]
    exact le_rfl
  exact (ENNReal.rpow_le_rpow_iff (by norm_num)).1 key

lemma GB.upper (h : GB μ b) (p : ℝ≥0∞) (hr : 1 ≤ p) (hr' : p ≠ ⊤) (L : E →L[ℝ] V) :
    eLpNorm L p μ ≤ cg (p * 2) * ‖Tm b L‖ₑ := by
  have := h.prob
  refine le_trans (eLpNorm_le_eLpNorm_of_exponent_le ?_ (by fun_prop)) (h.upper2 p hr hr' L)
  calc p = p * 1 := (mul_one p).symm
    _ ≤ p * 2 := by gcongr; norm_num

noncomputable def cl : ℝ≥0 := 4 * (cg (2 * 2) + 1) ^ 2

lemma GB.lower (h : GB μ b) (p : ℝ≥0∞) (hr : 1 ≤ p) (L : E →L[ℝ] V) :
    ‖Tm b L‖ₑ ≤ cl * eLpNorm L p μ := by
  have := h.prob
  have := h.gaussian
  refine le_trans ?_ (mul_le_mul_right (eLpNorm_le_eLpNorm_of_exponent_le hr (by fun_prop)) _)
  have hL : ∀ q : ℝ≥0∞, q ≠ ⊤ → MemLp L q μ := fun q hq => L.comp_memLp' (IsGaussian.memLp_id μ q hq)
  have i1 : Integrable (fun y => ‖L y‖) μ := ((hL 1 (by simp)).integrable le_rfl).norm
  have i2 : Integrable (fun y => ‖L y‖ ^ 2) μ :=
    (hL (2 : ℕ) (by simp)).integrable_norm_pow (by norm_num)
  have i4 : Integrable (fun y => ‖L y‖ ^ 4) μ :=
    (hL (4 : ℕ) (by simp)).integrable_norm_pow (by norm_num)
  have hS := h.sqV L (fun l => by
    have := (l.comp_memLp' (IsGaussian.memLp_id μ (2 : ℕ) (by simp))).integrable_norm_pow
      (by norm_num)
    simpa using this)
  set S := ‖Tm b L‖ with hSdef
  have hS0 : 0 ≤ S := norm_nonneg _
  set C : ℝ := (cg (2 * 2) : ℝ) + 1 with hC
  have hC1 : 1 ≤ C := by have := (cg (2 * 2)).2; simp [hC]
  have h4 : ∫ y, ‖L y‖ ^ 4 ∂μ ≤ C ^ 4 * S ^ 4 := by
    have h5 := h.upper2 2 (by norm_num) (by simp) L
    have e4 : (2 * 2 : ℝ≥0∞) = (4 : ℕ) := by norm_num
    have h6 : eLpNorm L (4 : ℕ) μ ≤ ENNReal.ofReal (C * S) := by
      rw [← e4]
      refine h5.trans ?_
      rw [ENNReal.ofReal_mul (by linarith), ← ofReal_norm]
      gcongr
      rw [hC, ← ENNReal.ofReal_coe_nnreal]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    rw [(hL (4 : ℕ) (by simp)).eLpNorm_eq_integral_rpow_norm (by simp) (by simp)] at h6
    have h7 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 h6
    have h8 : 0 ≤ ∫ y, ‖L y‖ ^ 4 ∂μ := integral_nonneg fun y => by positivity
    simp only [ENNReal.toReal_natCast, Real.rpow_natCast] at h7
    have h9 := pow_le_pow_left₀ (by positivity) h7 4
    rw [Real.rpow_inv_natCast_pow h8 (by norm_num)] at h9
    linarith [mul_pow C S 4]
  have h1e : eLpNorm L 1 μ = ENNReal.ofReal (∫ y, ‖L y‖ ∂μ) := by
    rw [eLpNorm_one_eq_lintegral_enorm,
      ofReal_integral_norm_eq_lintegral_enorm ((hL 1 (by simp)).integrable le_rfl)]
  set A := ∫ y, ‖L y‖ ∂μ with hA
  have hA0 : 0 ≤ A := integral_nonneg fun y => norm_nonneg _
  have hmain : S ≤ 4 * C ^ 2 * A := by
    rcases hS0.eq_or_lt with h0 | h0
    · rw [← h0]; positivity
    set t := 2 * C ^ 2 * S with ht
    have ht0 : 0 < t := by positivity
    have hp : ∀ y, ‖L y‖ ^ 2 ≤ t * ‖L y‖ + (t ^ 2)⁻¹ * ‖L y‖ ^ 4 := by
      intro y
      have hz := norm_nonneg (L y)
      set z := ‖L y‖
      rcases le_total z t with hzt | hzt
      · have : 0 ≤ (t ^ 2)⁻¹ * z ^ 4 := by positivity
        nlinarith
      · have h1 : z ^ 2 ≤ (t ^ 2)⁻¹ * z ^ 4 := by
          rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
          have := pow_le_pow_left₀ ht0.le hzt 2
          nlinarith [sq_nonneg z]
        have : 0 ≤ t * z := by positivity
        linarith
    have hI := integral_mono i2 ((i1.const_mul t).add (i4.const_mul (t ^ 2)⁻¹)) hp
    simp only [Pi.add_apply] at hI
    rw [integral_add (i1.const_mul t) (i4.const_mul (t ^ 2)⁻¹), integral_const_mul,
      integral_const_mul, hS, ← hA] at hI
    have h10 : (t ^ 2)⁻¹ * ∫ y, ‖L y‖ ^ 4 ∂μ ≤ S ^ 2 / 4 := by
      rw [inv_mul_eq_div, div_le_iff₀ (by positivity), ht]
      calc _ ≤ C ^ 4 * S ^ 4 := h4
        _ = _ := by ring
    have h11 : S ^ 2 * (3 / 4) ≤ 2 * C ^ 2 * S * A := by rw [← ht]; linarith
    have h12 : S * (3 / 4) ≤ 2 * C ^ 2 * A := by
      have : S * (S * (3 / 4)) ≤ S * (2 * C ^ 2 * A) := by nlinarith
      exact le_of_mul_le_mul_left this h0
    have : 0 ≤ C ^ 2 * A := by positivity
    linarith
  rw [h1e, ← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal (hmain.trans (le_of_eq ?_))
  simp [cl, hC]


lemma path_le {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
    [SecondCountableTopology Ω] (P : Measure Ω) [IsProbabilityMeasure P] (G : ℝ → Ω → V)
    (hG : Continuous (Function.uncurry G)) (p : ℝ) (hp : 1 ≤ p) (K : ℝ≥0∞) (a c : ℝ) (hac : a ≤ c)
    (h : ∀ s, eLpNorm (G s) (ENNReal.ofReal p) P ≤ K) :
    eLpNorm (fun ω => ∫ s in a..c, G s ω) (ENNReal.ofReal p) P ≤ ENNReal.ofReal (c - a) * K := by
  have hp0 : 0 < p := by linarith
  have e0 : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  have et : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have er : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hm : Measurable (fun z : Ω × ℝ => ‖G z.2 z.1‖ₑ ^ p) := by
    have : Continuous (fun z : Ω × ℝ => ‖G z.2 z.1‖ₑ) :=
      (hG.comp (continuous_snd.prodMk continuous_fst)).enorm
    exact this.measurable.pow_const p
  have hK : ∀ s, ∫⁻ ω, ‖G s ω‖ₑ ^ p ∂P ≤ K ^ p := by
    intro s
    have h1 := h s
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal e0 et, er, one_div] at h1
    exact (ENNReal.rpow_inv_le_iff hp0).1 h1
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal e0 et, er, one_div, ENNReal.rpow_inv_le_iff hp0]
  have hvol : volume (Set.Ioc a c) = ENNReal.ofReal (c - a) := Real.volume_Ioc
  have step : ∀ ω, ‖∫ s in a..c, G s ω‖ₑ ^ p ≤
      ENNReal.ofReal (c - a) ^ (p - 1) * ∫⁻ s in Set.Ioc a c, ‖G s ω‖ₑ ^ p := by
    intro ω
    have hc : Continuous (fun s => G s ω) := hG.comp (continuous_id.prodMk continuous_const)
    have h1 : ‖∫ s in a..c, G s ω‖ₑ ≤ ∫⁻ s in Set.Ioc a c, ‖G s ω‖ₑ := by
      rw [intervalIntegral.integral_of_le hac]
      exact enorm_integral_le_lintegral_enorm _
    have h2 := eLpNorm'_le_eLpNorm'_mul_rpow_measure_univ (μ := volume.restrict (Set.Ioc a c))
      (f := fun s => G s ω) (p := 1) (q := p) one_pos hp hc.aestronglyMeasurable
    simp only [eLpNorm'_eq_lintegral_enorm, ENNReal.rpow_one, div_one,
      Measure.restrict_apply_univ, hvol] at h2
    have h3 := ENNReal.rpow_le_rpow (h1.trans h2) hp0.le
    refine h3.trans (le_of_eq ?_)
    rw [ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      one_div_mul_cancel hp0.ne', ENNReal.rpow_one, mul_comm]
    congr 2
    field_simp
  calc ∫⁻ ω, ‖∫ s in a..c, G s ω‖ₑ ^ p ∂P
      ≤ ∫⁻ ω, (ENNReal.ofReal (c - a) ^ (p - 1) * ∫⁻ s in Set.Ioc a c, ‖G s ω‖ₑ ^ p) ∂P :=
        lintegral_mono step
    _ = ENNReal.ofReal (c - a) ^ (p - 1) * ∫⁻ ω, (∫⁻ s in Set.Ioc a c, ‖G s ω‖ₑ ^ p) ∂P := by
        rw [lintegral_const_mul]
        exact hm.lintegral_prod_right'
    _ = ENNReal.ofReal (c - a) ^ (p - 1) * ∫⁻ s : ℝ in Set.Ioc a c, ∫⁻ ω : Ω, ‖G s ω‖ₑ ^ p ∂P := by
        rw [lintegral_lintegral_swap hm.aemeasurable]
    _ ≤ ENNReal.ofReal (c - a) ^ (p - 1) * ∫⁻ _ : ℝ in Set.Ioc a c, K ^ p := by
        gcongr with s
        exact hK s
    _ = (ENNReal.ofReal (c - a) * K) ^ p := by
        rw [setLIntegral_const, hvol, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, mul_comm (K ^ p),
          ← mul_assoc]
        congr 1
        nth_rw 2 [← ENNReal.rpow_one (ENNReal.ofReal (c - a))]
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by linarith) (by norm_num)]
        congr 1; ring

section prod
variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X]

lemma prod_eq (ν : Measure X) [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
    (A : X → E →L[ℝ] V) (hA : Continuous A) (p : ℝ) (hp : 1 ≤ p) :
    eLpNorm (fun z : X × E => A z.1 z.2) (ENNReal.ofReal p) (ν.prod μ) ^ p =
      ∫⁻ x, eLpNorm (A x) (ENNReal.ofReal p) μ ^ p ∂ν := by
  have hp0 : 0 < p := by linarith
  have e0 : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  have et : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have er : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  have hc : Continuous (fun z : X × E => A z.1 z.2) := by fun_prop
  simp_rw [eLpNorm_eq_lintegral_rpow_enorm_toReal e0 et, er, one_div, ENNReal.rpow_inv_rpow hp0.ne']
  rw [lintegral_prod _ (hc.enorm.measurable.pow_const p).aemeasurable]

lemma GB.prod_upper (h : GB μ b) (ν : Measure X) [IsProbabilityMeasure ν]
    (A : X → E →L[ℝ] V) (hA : Continuous A) (p : ℝ) (hp : 1 ≤ p) :
    eLpNorm (fun z : X × E => A z.1 z.2) (ENNReal.ofReal p) (ν.prod μ) ≤
      cg (ENNReal.ofReal p * 2) * eLpNorm (fun x => Tm b (A x)) (ENNReal.ofReal p) ν := by
  have := h.prob
  have hp0 : 0 < p := by linarith
  have e0 : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  have et : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have er : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  rw [← ENNReal.rpow_le_rpow_iff hp0, prod_eq ν A hA p hp, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (f := fun x => Tm b (A x)) e0 et, er, one_div,
    ENNReal.rpow_inv_rpow hp0.ne', ← lintegral_const_mul' _ _ (by simp [hp0.le])]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  exact ENNReal.rpow_le_rpow (h.upper _ (by simpa using hp) et _) hp0.le

lemma GB.prod_lower (h : GB μ b) (ν : Measure X) [IsProbabilityMeasure ν]
    (A : X → E →L[ℝ] V) (hA : Continuous A) (p : ℝ) (hp : 1 ≤ p) :
    eLpNorm (fun x => Tm b (A x)) (ENNReal.ofReal p) ν ≤
      cl * eLpNorm (fun z : X × E => A z.1 z.2) (ENNReal.ofReal p) (ν.prod μ) := by
  have := h.prob
  have hp0 : 0 < p := by linarith
  have e0 : ENNReal.ofReal p ≠ 0 := by simpa using hp0
  have et : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  have er : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp0.le
  rw [← ENNReal.rpow_le_rpow_iff hp0, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, prod_eq ν A hA p hp,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (f := fun x => Tm b (A x)) e0 et, er, one_div,
    ENNReal.rpow_inv_rpow hp0.ne', ← lintegral_const_mul' _ _ (by simp [hp0.le])]
  refine lintegral_mono fun x => ?_
  rw [← ENNReal.mul_rpow_of_nonneg _ _ hp0.le]
  exact ENNReal.rpow_le_rpow (h.lower _ (by simpa using hp) _) hp0.le

end prod

noncomputable def dT (b : Fin n → E) (f : E → V) : E → PiLp 2 (fun _ : Fin n => V) :=
  fun x => Tm b (fderiv ℝ f x)

set_option maxHeartbeats 1000000 in
lemma rot_sub (h : GB μ b) [CompleteSpace V] (g : E → V) (hg : ContDiff ℝ 1 g) (p : ℝ) (hp : 1 ≤ p)
    (θ : ℝ) (hθ : 0 ≤ θ) :
    eLpNorm (fun z : E × E => g (Real.cos θ • z.1 + Real.sin θ • z.2) - g z.1)
      (ENNReal.ofReal p) (μ.prod μ) ≤
      ENNReal.ofReal θ * (cg (ENNReal.ofReal p * 2) * eLpNorm (dT b g) (ENNReal.ofReal p) μ) := by
  have := h.prob
  have hd : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  let G : ℝ → E × E → V := fun s z =>
    fderiv ℝ g (Real.cos s • z.1 + Real.sin s • z.2) (-Real.sin s • z.1 + Real.cos s • z.2)
  have hG : Continuous (Function.uncurry G) := by
    refine Continuous.clm_apply (hd.comp ?_) ?_ <;> fun_prop
  have hF : ∀ z : E × E, g (Real.cos θ • z.1 + Real.sin θ • z.2) - g z.1 = ∫ s in (0 : ℝ)..θ, G s z := by
    intro z
    have hder : ∀ s ∈ Set.uIcc 0 θ,
        HasDerivAt (fun s : ℝ => g (Real.cos s • z.1 + Real.sin s • z.2)) (G s z) s := by
      intro s _
      have h1 : HasDerivAt (fun s : ℝ => Real.cos s • z.1 + Real.sin s • z.2)
          (-Real.sin s • z.1 + Real.cos s • z.2) s :=
        ((Real.hasDerivAt_cos s).smul_const z.1).add ((Real.hasDerivAt_sin s).smul_const z.2)
      have h2 := ((hg.differentiable one_ne_zero
        (Real.cos s • z.1 + Real.sin s • z.2)).hasFDerivAt).comp_hasDerivAt s h1
      exact h2
    have hc : Continuous (fun s => G s z) :=
      hG.comp (by fun_prop : Continuous (fun s : ℝ => (s, z)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hc.intervalIntegrable _ _)]
    simp
  simp_rw [hF]
  have := path_le (μ.prod μ) G hG p hp
    (cg (ENNReal.ofReal p * 2) * eLpNorm (dT b g) (ENNReal.ofReal p) μ) 0 θ hθ ?_
  · simpa using this
  intro s
  have hc : Continuous (fun z : E × E => fderiv ℝ g z.1 z.2) := by fun_prop
  have h2 := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal p)
    (hc.aestronglyMeasurable (μ := μ.prod μ)) (h.rot s)
  refine le_trans (le_of_eq h2) ?_
  exact h.prod_upper μ (fderiv ℝ g) hd p hp

set_option maxHeartbeats 2000000 in
lemma interp (h : GB μ b) [CompleteSpace V] (f : E → V) (hf : ContDiff ℝ 2 f) (p : ℝ) (hp : 1 ≤ p)
    (φ : ℝ) (hφ : 0 < φ) (hφ1 : φ ≤ 1) :
    ENNReal.ofReal (2 * Real.sin φ) * eLpNorm (dT b f) (ENNReal.ofReal p) μ ≤
      cl * (2 * eLpNorm f (ENNReal.ofReal p) μ +
        ENNReal.ofReal Real.pi * (ENNReal.ofReal (Real.sin φ) * (cg (ENNReal.ofReal p * 2) *
          (ENNReal.ofReal φ * (cg (ENNReal.ofReal p * 2) *
            eLpNorm (dT b (dT b f)) (ENNReal.ofReal p) μ))))) := by
  have := h.prob
  have hp0 : 0 < p := by linarith
  have hp1 : 1 ≤ ENNReal.ofReal p := by simpa using hp
  have hpi := Real.pi_gt_three
  have hs0 : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have hd : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have hdc := hd.continuous
  have hfc := hf.continuous
  have hdT : ContDiff ℝ 1 (dT b f) := (Tm (V := V) b).contDiff.comp hd
  set α := Real.cos φ with hα
  set β := Real.sin φ with hβ
  set Cu := (cg (ENNReal.ofReal p * 2) : ℝ≥0∞)
  set a2 := eLpNorm (dT b (dT b f)) (ENNReal.ofReal p) μ
  set P := μ.prod (μ.prod μ) with hP
  -- the integrand after rotation
  let H : E × E × E → V := fun z =>
    β • (fderiv ℝ f (α • z.1 + β • z.2.1) - fderiv ℝ f z.1) z.2.2
  have hHc : Continuous H := by
    refine Continuous.const_smul (Continuous.clm_apply ((hdc.comp ?_).sub (hdc.comp ?_)) ?_) β <;>
      fun_prop
  have hH : eLpNorm H (ENNReal.ofReal p) P ≤
      ENNReal.ofReal β * (Cu * (ENNReal.ofReal φ * (Cu * a2))) := by
    have h1 := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal p)
      (hHc.aestronglyMeasurable (μ := P)) (measurePreserving_prodAssoc μ μ μ)
    rw [← h1]
    let A : E × E → E →L[ℝ] V := fun x => fderiv ℝ f (α • x.1 + β • x.2) - fderiv ℝ f x.1
    have hA : Continuous A := by
      refine (hdc.comp ?_).sub (hdc.comp ?_) <;> fun_prop
    have h2 : (H ∘ (MeasurableEquiv.prodAssoc : (E × E) × E ≃ᵐ E × E × E)) =
        β • (fun z : (E × E) × E => A z.1 z.2) := rfl
    rw [h2, eLpNorm_const_smul, Real.enorm_eq_ofReal hs0.le]
    gcongr
    refine (h.prod_upper (μ.prod μ) A hA p hp).trans ?_
    gcongr
    have h3 : (fun x => Tm b (A x)) = fun z : E × E => dT b f (α • z.1 + β • z.2) - dT b f z.1 := by
      ext1 z; simp only [A, dT, map_sub]
    rw [h3]
    exact rot_sub h (dT b f) hdT p hp φ hφ.le
  let G : ℝ → E × E × E → V := fun s z =>
    H (z.1, (Real.cos s • z.2.1 + Real.sin s • z.2.2, -Real.sin s • z.2.1 + Real.cos s • z.2.2))
  have hG : Continuous (Function.uncurry G) := hHc.comp (by fun_prop)
  have hGle : ∀ s, eLpNorm (G s) (ENNReal.ofReal p) P ≤
      ENNReal.ofReal β * (Cu * (ENNReal.ofReal φ * (Cu * a2))) := by
    intro s
    refine le_trans (le_of_eq ?_) hH
    exact eLpNorm_comp_measurePreserving (p := ENNReal.ofReal p)
      (hHc.aestronglyMeasurable (μ := P)) ((MeasurePreserving.id μ).prod (h.rot s))
  have hpath := path_le P G hG p hp _ (-(Real.pi / 2)) (Real.pi / 2) (by linarith) hGle
  have hF : ∀ z : E × E × E, (2 * β) • fderiv ℝ f z.1 z.2.2 =
      f (α • z.1 + β • z.2.2) - f (α • z.1 + (-β) • z.2.2) -
        ∫ s in (-(Real.pi / 2))..(Real.pi / 2), G s z := by
    intro z
    have hder : ∀ s ∈ Set.uIcc (-(Real.pi / 2)) (Real.pi / 2),
        HasDerivAt (fun s : ℝ => f (α • z.1 + β • (Real.cos s • z.2.1 + Real.sin s • z.2.2)) -
          β • fderiv ℝ f z.1 (Real.cos s • z.2.1 + Real.sin s • z.2.2)) (G s z) s := by
      intro s _
      have h1 : HasDerivAt (fun s : ℝ => Real.cos s • z.2.1 + Real.sin s • z.2.2)
          (-Real.sin s • z.2.1 + Real.cos s • z.2.2) s :=
        ((Real.hasDerivAt_cos s).smul_const z.2.1).add ((Real.hasDerivAt_sin s).smul_const z.2.2)
      have h2 := (h1.const_smul β).const_add (α • z.1)
      have h3 := ((hf.differentiable two_ne_zero _).hasFDerivAt).comp_hasDerivAt s h2
      have h4 := ((fderiv ℝ f z.1).hasFDerivAt.comp_hasDerivAt s h1).const_smul β
      refine (h3.sub h4).congr_deriv ?_
      change _ = β • (fderiv ℝ f (α • z.1 + β • (Real.cos s • z.2.1 + Real.sin s • z.2.2)) -
        fderiv ℝ f z.1) (-Real.sin s • z.2.1 + Real.cos s • z.2.2)
      rw [sub_apply, smul_sub, map_smul]
      rfl
    have hc : Continuous (fun s => G s z) :=
      hG.comp (by fun_prop : Continuous (fun s : ℝ => (s, z)))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hc.intervalIntegrable _ _)]
    simp only [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_two, Real.sin_pi_div_two, zero_smul,
      one_smul, zero_add, neg_smul, map_neg, smul_neg, two_mul, add_smul]
    abel
  have hpair : ∀ θ : ℝ, eLpNorm (fun z : E × E × E => f (Real.cos θ • z.1 + Real.sin θ • z.2.2))
      (ENNReal.ofReal p) P = eLpNorm f (ENNReal.ofReal p) μ := by
    intro θ
    have m1 : MeasurePreserving (Prod.map id Prod.snd : E × E × E → E × E) P (μ.prod μ) :=
      (MeasurePreserving.id μ).prod measurePreserving_snd
    have m2 := (measurePreserving_fst (μ := μ) (ν := μ)).comp ((h.rot θ).comp m1)
    exact eLpNorm_comp_measurePreserving (p := ENNReal.ofReal p)
      (hfc.aestronglyMeasurable (μ := μ)) m2
  have hp1' := hpair φ
  have hp2' := hpair (-φ)
  rw [Real.cos_neg, Real.sin_neg] at hp2'
  have hI : Continuous (fun z => ∫ s in (-(Real.pi / 2))..(Real.pi / 2), G s z) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z s => G s z) (hG.comp continuous_swap) _ _
  have hL : eLpNorm (fun z : E × E × E => (2 * β) • fderiv ℝ f z.1 z.2.2) (ENNReal.ofReal p) P ≤
      2 * eLpNorm f (ENNReal.ofReal p) μ + ENNReal.ofReal Real.pi *
        (ENNReal.ofReal β * (Cu * (ENNReal.ofReal φ * (Cu * a2)))) := by
    simp_rw [hF]
    refine (eLpNorm_sub_le (Continuous.aestronglyMeasurable (by fun_prop))
      hI.aestronglyMeasurable hp1).trans ?_
    refine add_le_add ?_ ?_
    · refine (eLpNorm_sub_le (Continuous.aestronglyMeasurable (by fun_prop))
        (Continuous.aestronglyMeasurable (by fun_prop)) hp1).trans ?_
      rw [hp1', hp2', two_mul]
    · refine hpath.trans (le_of_eq ?_)
      congr 2; ring
  have hE : eLpNorm (fun z : E × E × E => (2 * β) • fderiv ℝ f z.1 z.2.2) (ENNReal.ofReal p) P =
      ENNReal.ofReal (2 * β) * eLpNorm (fun z : E × E => fderiv ℝ f z.1 z.2) (ENNReal.ofReal p)
        (μ.prod μ) := by
    have m1 : MeasurePreserving (Prod.map id Prod.snd : E × E × E → E × E) P (μ.prod μ) :=
      (MeasurePreserving.id μ).prod measurePreserving_snd
    have hc : Continuous (fun z : E × E => fderiv ℝ f z.1 z.2) := by fun_prop
    have h1 := eLpNorm_comp_measurePreserving (p := ENNReal.ofReal p)
      (hc.aestronglyMeasurable (μ := μ.prod μ)) m1
    have e1 : ENNReal.ofReal (2 * β) = ‖2 * β‖ₑ := (Real.enorm_eq_ofReal (by positivity)).symm
    rw [← h1, e1, ← eLpNorm_const_smul]
    rfl
  calc _ ≤ ENNReal.ofReal (2 * β) * (cl * eLpNorm (fun z : E × E => fderiv ℝ f z.1 z.2)
        (ENNReal.ofReal p) (μ.prod μ)) := by
        gcongr
        exact h.prod_lower μ (fderiv ℝ f) hdc p hp
    _ = cl * eLpNorm (fun z : E × E × E => (2 * β) • fderiv ℝ f z.1 z.2.2) (ENNReal.ofReal p) P := by
        rw [hE]; ring
    _ ≤ _ := by gcongr


lemma dT_temp (b : Fin n → E) (f : E → V) (hf : f.HasTemperateGrowth) :
    (dT b f).HasTemperateGrowth := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.1.fderiv_right (by simp)
  refine ⟨(Tm (V := V) b).contDiff.comp hd, fun m => ?_⟩
  obtain ⟨k, C, hC⟩ := hf.2 (m + 1)
  refine ⟨k, ‖Tm (V := V) b‖ * C, fun x => ?_⟩
  have h1 : iteratedFDeriv ℝ m (dT b f) x =
      (Tm (V := V) b).compContinuousMultilinearMap (iteratedFDeriv ℝ m (fderiv ℝ f) x) :=
    (Tm (V := V) b).iteratedFDeriv_comp_left hd.contDiffAt (by exact_mod_cast le_top)
  rw [h1, mul_assoc]
  refine (ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_fderiv]
  exact mul_le_mul_of_nonneg_left (hC x) (norm_nonneg _)

lemma temp_fin (h : GB μ b) (f : E → V) (hf : f.HasTemperateGrowth) (q : ℝ≥0∞) (hq : q ≠ ⊤) :
    eLpNorm f q μ ≠ ⊤ := by
  have := h.prob
  have := h.gaussian
  obtain ⟨k, C, hC⟩ := hf.2 0
  have h1 : ∀ x, ‖f x‖ ≤ |C| * ‖‖(1 + ‖x‖ : ℝ)‖ ^ ((k : ℝ) + 1)‖ := by
    intro x
    have h2 := hC x
    rw [norm_iteratedFDeriv_zero] at h2
    have h3 : (1 : ℝ) ≤ 1 + ‖x‖ := by linarith [norm_nonneg x]
    have h4 : ‖‖(1 + ‖x‖ : ℝ)‖ ^ ((k : ℝ) + 1)‖ = (1 + ‖x‖) ^ (k + 1) := by
      rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
      exact_mod_cast Real.rpow_natCast (1 + ‖x‖) (k + 1)
    rw [h4]
    calc ‖f x‖ ≤ C * (1 + ‖x‖) ^ k := h2
      _ ≤ |C| * (1 + ‖x‖) ^ k := by gcongr; exact le_abs_self C
      _ ≤ |C| * (1 + ‖x‖) ^ (k + 1) := by gcongr <;> simp
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hM : MemLp (fun x : E => 1 + ‖x‖) (q * ENNReal.ofReal ((k : ℝ) + 1)) μ :=
    (memLp_const (1 : ℝ)).add
      (IsGaussian.memLp_id μ _ (ENNReal.mul_ne_top hq ENNReal.ofReal_ne_top)).norm
  have h5 := eLpNorm_norm_rpow (μ := μ) (p := q) (fun x : E => 1 + ‖x‖) hk
  refine ne_top_of_le_ne_top ?_ (eLpNorm_le_mul_eLpNorm_of_ae_le_mul (Filter.Eventually.of_forall h1) q)
  rw [h5]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg hk.le hM.2.ne)

noncomputable def KK (p : ℝ) : ℝ := cl * (2 + Real.pi * (cg (ENNReal.ofReal p * 2) : ℝ) ^ 2) + 1

lemma KK_pos (p : ℝ) : 0 < KK p := by unfold KK; positivity

lemma interpR (h : GB μ b) [CompleteSpace V] (f : E → V) (hf : f.HasTemperateGrowth) (p : ℝ)
    (hp : 1 ≤ p) (φ : ℝ) (hφ : 0 < φ) (hφ1 : φ ≤ 1) :
    φ * (eLpNorm (dT b f) (ENNReal.ofReal p) μ).toReal ≤
      KK p * ((eLpNorm f (ENNReal.ofReal p) μ).toReal +
        φ ^ 2 * (eLpNorm (dT b (dT b f)) (ENNReal.ofReal p) μ).toReal) := by
  have h1 := interp h f (by exact_mod_cast contDiff_infty.1 hf.1 2) p hp φ hφ hφ1
  have f0 := temp_fin h f hf (ENNReal.ofReal p) ENNReal.ofReal_ne_top
  have f2 := temp_fin h _ (dT_temp b _ (dT_temp b f hf)) (ENNReal.ofReal p) ENNReal.ofReal_ne_top
  have hpi := Real.pi_gt_three
  have hpi4 := Real.pi_le_four
  have hs0 : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ (by linarith)
  have hs1 : Real.sin φ ≤ φ := Real.sin_le hφ.le
  have hs2 := Real.mul_le_sin hφ.le (by linarith)
  have hs3 : φ ≤ 2 * Real.sin φ := by
    have : 1 / 2 * φ ≤ 2 / Real.pi * φ := by
      refine mul_le_mul_of_nonneg_right ?_ hφ.le
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith
  have h2 := ENNReal.toReal_mono (by finiteness) h1
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_add (by finiteness) (by finiteness)]
    at h2
  simp only [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofNat] at h2
  rw [ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h2
  set a0 := (eLpNorm f (ENNReal.ofReal p) μ).toReal
  set a1 := (eLpNorm (dT b f) (ENNReal.ofReal p) μ).toReal
  set a2 := (eLpNorm (dT b (dT b f)) (ENNReal.ofReal p) μ).toReal
  have p0 : 0 ≤ a0 := ENNReal.toReal_nonneg
  have p1 : 0 ≤ a1 := ENNReal.toReal_nonneg
  have p2 : 0 ≤ a2 := ENNReal.toReal_nonneg
  set c : ℝ := (cg (ENNReal.ofReal p * 2) : ℝ) with hc
  have hc0 : 0 ≤ c := NNReal.coe_nonneg _
  have hl0 : 0 ≤ (cl : ℝ) := NNReal.coe_nonneg _
  have u1 : φ * a1 ≤ cl * (2 * a0 + Real.pi * (φ * (c * (φ * (c * a2))))) := by
    calc φ * a1 ≤ 2 * Real.sin φ * a1 := by gcongr
      _ ≤ _ := h2
      _ ≤ _ := by gcongr
  refine u1.trans ?_
  have e : KK p * (a0 + φ ^ 2 * a2) - cl * (2 * a0 + Real.pi * (φ * (c * (φ * (c * a2))))) =
      cl * (Real.pi * c ^ 2) * a0 + cl * 2 * (φ ^ 2 * a2) + (a0 + φ ^ 2 * a2) := by
    simp only [KK, ← hc]; ring
  have : 0 ≤ KK p * (a0 + φ ^ 2 * a2) - cl * (2 * a0 + Real.pi * (φ * (c * (φ * (c * a2))))) := by
    rw [e]; positivity
  linarith

end

section alg

lemma alg1 (K : ℝ) (hK : 0 < K) (k : ℕ) : ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℕ → ℝ,
    (∀ j, 0 ≤ a j) → (∀ j φ, 0 < φ → φ ≤ 1 → φ * a (j + 1) ≤ K * (a j + φ ^ 2 * a (j + 2))) →
    a k ≤ C * a 0 + η * a (k + 1) := by
  induction k with
  | zero =>
    intro η hη
    refine ⟨1, zero_le_one, fun a ha _ => ?_⟩
    have := mul_nonneg hη.le (ha 1)
    simpa using this
  | succ k ih =>
    intro η hη
    set φ := min 1 (η / (2 * K)) with hφ
    have hφ0 : 0 < φ := lt_min one_pos (by positivity)
    have hφ1 : φ ≤ 1 := min_le_left _ _
    have hφ2 : 2 * K * φ ≤ η := by
      have : φ ≤ η / (2 * K) := min_le_right _ _
      rw [le_div_iff₀ (by positivity)] at this
      linarith
    obtain ⟨C, hC, h⟩ := ih (φ / (2 * K)) (by positivity)
    refine ⟨2 * K * C / φ, by positivity, fun a ha hi => ?_⟩
    have h1 := h a ha hi
    have h2 := hi k φ hφ0 hφ1
    have h3 : K * a k ≤ K * C * a 0 + φ / 2 * a (k + 1) := by
      calc K * a k ≤ K * (C * a 0 + φ / (2 * K) * a (k + 1)) := by gcongr
        _ = _ := by field_simp
    have h4 : φ * a (k + 1) ≤ 2 * K * C * a 0 + φ * (2 * K * φ * a (k + 2)) := by nlinarith
    have h5 : a (k + 1) ≤ 2 * K * C / φ * a 0 + 2 * K * φ * a (k + 2) := by
      refine le_of_mul_le_mul_left (h4.trans (le_of_eq ?_)) hφ0
      field_simp
    have h6 := mul_le_mul_of_nonneg_right hφ2 (ha (k + 2))
    show a (k + 1) ≤ _ + η * a (k + 2)
    linarith

lemma alg2 (K : ℝ) (hK : 0 < K) (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℕ → ℝ,
    (∀ j, 0 ≤ a j) → (∀ j φ, 0 < φ → φ ≤ 1 → φ * a (j + 1) ≤ K * (a j + φ ^ 2 * a (j + 2))) →
    ∀ j ≤ k, a j ≤ C * (a 0 + a k) := by
  induction k with
  | zero =>
    refine ⟨1, zero_le_one, fun a ha _ j hj => ?_⟩
    obtain rfl : j = 0 := by omega
    linarith [ha 0]
  | succ k ih =>
    obtain ⟨C0, hC0, h0⟩ := ih
    obtain ⟨C1, hC1, h1⟩ := alg1 K hK k 1 one_pos
    refine ⟨C0 * (1 + C1) + 1, by positivity, fun a ha hi j hj => ?_⟩
    have p0 := ha 0
    have p1 := ha (k + 1)
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · have h2 := h0 a ha hi j (by omega)
      have h3 := h1 a ha hi
      have h4 : a 0 + a k ≤ (1 + C1) * (a 0 + a (k + 1)) := by
        have := mul_nonneg hC1 p1
        nlinarith
      calc a j ≤ C0 * (a 0 + a k) := h2
        _ ≤ C0 * ((1 + C1) * (a 0 + a (k + 1))) := by gcongr
        _ ≤ _ := by nlinarith
    · obtain rfl : j = k + 1 := by omega
      have : 0 ≤ C0 * (1 + C1) * (a 0 + a (k + 1)) := by positivity
      nlinarith

end alg

section nrm
universe v
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] {n : ℕ}

noncomputable def Nrm (b : Fin n → E) : (j : ℕ) → {V : Type v} → [NormedAddCommGroup V] →
    [InnerProductSpace ℝ V] → (E → V) → E → ℝ
  | 0, _, _, _, f, x => ‖f x‖
  | j + 1, _, _, _, f, x => Nrm b j (dT b f) x

lemma Nrm_nonneg (b : Fin n → E) (j : ℕ) : ∀ {V : Type v} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (f : E → V) (x : E), 0 ≤ Nrm b j f x := by
  induction j with
  | zero => intro V _ _ f x; exact norm_nonneg _
  | succ j ih => intro V _ _ f x; exact ih (dT b f) x

lemma Nrm_fin {μ : Measure E} {b : Fin n → E} (h : GB μ b) (q : ℝ≥0∞) (hq : q ≠ ⊤) (j : ℕ) :
    ∀ {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (f : E → V)
    (_ : f.HasTemperateGrowth), eLpNorm (Nrm b j f) q μ ≠ ⊤ ∧ Continuous (Nrm b j f) := by
  induction j with
  | zero =>
    intro V _ _ f hf
    refine ⟨?_, hf.1.continuous.norm⟩
    have := temp_fin h f hf q hq
    rw [← eLpNorm_norm] at this
    exact this
  | succ j ih => intro V _ _ f hf; exact ih (dT b f) (dT_temp b f hf)

lemma Nrm_interp {μ : Measure E} {b : Fin n → E} (h : GB μ b) (p : ℝ) (hp : 1 ≤ p) (φ : ℝ)
    (hφ : 0 < φ) (hφ1 : φ ≤ 1) (j : ℕ) :
    ∀ {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V] (f : E → V)
    (_ : f.HasTemperateGrowth),
    φ * (eLpNorm (Nrm b (j + 1) f) (ENNReal.ofReal p) μ).toReal ≤
      KK p * ((eLpNorm (Nrm b j f) (ENNReal.ofReal p) μ).toReal +
        φ ^ 2 * (eLpNorm (Nrm b (j + 2) f) (ENNReal.ofReal p) μ).toReal) := by
  induction j with
  | zero =>
    intro V _ _ _ f hf
    have := interpR h f hf p hp φ hφ hφ1
    rw [← eLpNorm_norm f, ← eLpNorm_norm (dT b f), ← eLpNorm_norm (dT b (dT b f))] at this
    exact this
  | succ j ih => intro V _ _ _ f hf; exact ih (dT b f) (dT_temp b f hf)

def snocE (j n : ℕ) : (Fin j → Fin n) × Fin n ≃ (Fin (j + 1) → Fin n) where
  toFun q := Fin.snoc (α := fun _ => Fin n) q.1 q.2
  invFun m := (Fin.init m, m (Fin.last j))
  left_inv q := by simp
  right_inv m := by simp

lemma Nrm_sq (b : Fin n → E) (j : ℕ) : ∀ {V : Type v} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] (f : E → V) (_ : ContDiff ℝ (⊤ : ℕ∞) f) (x : E),
    Nrm b j f x ^ 2 = ∑ l : Fin j → Fin n, ‖iteratedFDeriv ℝ j f x (fun a => b (l a))‖ ^ 2 := by
  induction j with
  | zero => intro V _ _ f hf x; simp [Nrm]
  | succ j ih =>
    intro V _ _ f hf x
    have hd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ f) := hf.fderiv_right (by simp)
    have h1 : iteratedFDeriv ℝ j (dT b f) x =
        (Tm (V := V) b).compContinuousMultilinearMap (iteratedFDeriv ℝ j (fderiv ℝ f) x) :=
      (Tm (V := V) b).iteratedFDeriv_comp_left hd.contDiffAt (by exact_mod_cast le_top)
    have h2 := ih (dT b f) ((Tm (V := V) b).contDiff.comp hd) x
    have h3 : Nrm b (j + 1) f x = Nrm b j (dT b f) x := rfl
    rw [h3, h2, h1, ← (snocE j n).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply, Tm_norm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedFDeriv_succ_apply_right]
    have e1 : Fin.init (fun a => b (snocE j n (l, i) a)) = fun a => b (l a) := by
      ext1 a; simp [Fin.init, snocE]
    have e2 : b (snocE j n (l, i) (Fin.last j)) = b i := by simp [snocE]
    rw [e1, e2]

end nrm

section final
open OMA.S_arxiv_2608_24702_c2
universe u v w
variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {V : Type v} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {Ξ : Type w} [MeasurableSpace Ξ]

lemma exists_b {m : ℕ} (h : Fin m → H) : ∃ (n : ℕ) (b : Fin n → EuclideanSpace ℝ (Fin m)),
    ∀ i i', ∑ l, b l i * b l i' = ⟪h i, h i'⟫ := by
  let S := Submodule.span ℝ (Set.range h)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range h)
  let e := stdOrthonormalBasis ℝ S
  let g : Fin m → S := fun i => ⟨h i, Submodule.subset_span ⟨i, rfl⟩⟩
  refine ⟨_, fun l => WithLp.toLp 2 (fun i => ⟪e l, g i⟫), fun i i' => ?_⟩
  have h1 := e.sum_inner_mul_inner (g i) (g i')
  have h2 : ⟪g i, g i'⟫ = ⟪h i, h i'⟫ := rfl
  rw [← h2, ← h1]
  refine Finset.sum_congr rfl fun l _ => ?_
  show ⟪e l, g i⟫ * ⟪e l, g i'⟫ = _
  rw [real_inner_comm (e l) (g i)]

lemma vec_eq {m : ℕ} (x : EuclideanSpace ℝ (Fin m)) :
    x = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

lemma normD_eq (F : Cylindrical H V) (W : H → Ξ → ℝ) {n : ℕ}
    (b : Fin n → EuclideanSpace ℝ (Fin F.m)) (hb : ∀ i i', ∑ l, b l i * b l i' = ⟪F.h i, F.h i'⟫)
    (j : ℕ) (ω : Ξ) : F.normD W j ω = Nrm b j F.f (F.coords W ω) := by
  rw [← Real.sqrt_sq (Nrm_nonneg b j F.f (F.coords W ω)), Nrm_sq b j F.f F.smooth.1]
  unfold Cylindrical.normD
  congr 1
  have h1 : ∀ l : Fin j → Fin n, iteratedFDeriv ℝ j F.f (F.coords W ω) (fun a => b (l a)) =
      ∑ i : Fin j → Fin F.m, (∏ a, b (l a) (i a)) • F.partialDeriv i (F.coords W ω) := by
    intro l
    have h2 : (fun a => b (l a)) =
        fun a => ∑ i, b (l a) i • EuclideanSpace.single i (1 : ℝ) := by
      ext1 a; exact vec_eq _
    rw [h2, ContinuousMultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact ContinuousMultilinearMap.map_smul_univ _ _ _
  have h3 : ∀ l : Fin j → Fin n,
      ‖iteratedFDeriv ℝ j F.f (F.coords W ω) (fun a => b (l a))‖ ^ 2 =
      ∑ i : Fin j → Fin F.m, ∑ i' : Fin j → Fin F.m, (∏ a, b (l a) (i a) * b (l a) (i' a)) *
        ⟪F.partialDeriv i (F.coords W ω), F.partialDeriv i' (F.coords W ω)⟫ := by
    intro l
    rw [h1, ← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [real_inner_smul_left, real_inner_smul_right, Finset.prod_mul_distrib, mul_assoc]
  simp_rw [h3]
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Eq.trans ?_ Finset.sum_comm
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [← Finset.sum_mul]
  congr 1
  simp_rw [← hb]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma law (P : Measure Ξ) [IsProbabilityMeasure P] (W : H → Ξ → ℝ) (hW : IsIsonormal W P)
    (F : Cylindrical H V) {n : ℕ} (b : Fin n → EuclideanSpace ℝ (Fin F.m))
    (hb : ∀ i i', ∑ l, b l i * b l i' = ⟪F.h i, F.h i'⟫) :
    AEMeasurable (F.coords W) P ∧ GB (P.map (F.coords W)) b := by
  have hae : ∀ h, AEMeasurable (W h) P := fun h => hW.gaussian.aemeasurable h
  have hcm : AEMeasurable (F.coords W) P :=
    (WithLp.measurable_toLp 2 _).comp_aemeasurable (aemeasurable_pi_lambda _ fun i => hae (F.h i))
  refine ⟨hcm, fun l => ?_⟩
  have hG : HasGaussianLaw (F.coords W) P :=
    (hW.gaussian.comp_right F.h |>.hasGaussianLaw Finset.univ).map
      (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin F.m => ℝ)).symm :
        (Fin F.m → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin F.m)).comp
        (ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj
          (R := ℝ) (φ := fun _ : (Finset.univ : Finset (Fin F.m)) => ℝ) ⟨i, Finset.mem_univ i⟩))
  have hL : HasGaussianLaw (fun ω => l (F.coords W ω)) P := hG.map l
  have := hL.isGaussian_map
  set c : Fin F.m → ℝ := fun i => l (EuclideanSpace.single i 1) with hc
  have hl : ∀ x : EuclideanSpace ℝ (Fin F.m), l x = ∑ i, x i * c i := by
    intro x
    conv_lhs => rw [vec_eq x]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  have h2 : ∀ h, MemLp (W h) 2 P := fun h => (hW.gaussian.hasGaussianLaw_eval h).memLp_two
  have hm : ∫ ω, l (F.coords W ω) ∂P = 0 := by
    simp_rw [hl]
    change ∫ ω, ∑ i, W (F.h i) ω * c i ∂P = 0
    rw [integral_finsetSum _ fun i _ => ((h2 (F.h i)).integrable (by norm_num)).mul_const _]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [integral_mul_const]
    have := hW.mean_zero (F.h i)
    change (∫ ω, W (F.h i) ω ∂P) * _ = 0
    rw [this, zero_mul]
  have hv : ∫ ω, l (F.coords W ω) ^ 2 ∂P = ∑ a, l (b a) ^ 2 := by
    have e1 : ∀ x : EuclideanSpace ℝ (Fin F.m), l x ^ 2 =
        ∑ i, ∑ i', x i * x i' * (c i * c i') := by
      intro x
      rw [hl, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => by ring
    have hint : ∀ i i', Integrable (fun ω => W (F.h i) ω * W (F.h i') ω * (c i * c i')) P :=
      fun i i' => ((h2 (F.h i)).integrable_mul (h2 (F.h i'))).mul_const _
    simp_rw [e1]
    change ∫ ω, ∑ i, ∑ i', W (F.h i) ω * W (F.h i') ω * (c i * c i') ∂P = _
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun i' _ => hint i i']
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun i' _ => hint i i']
    refine Eq.trans ?_ Finset.sum_comm
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [integral_mul_const, ← Finset.sum_mul, hb]
    congr 1
    exact hW.covariance (F.h i) (F.h i')
  rw [AEMeasurable.map_map_of_aemeasurable (by fun_prop) hcm]
  have hlm : AEMeasurable (fun ω => l (F.coords W ω)) P := l.continuous.measurable.comp_aemeasurable hcm
  have hk := IsGaussian.map_eq_gaussianReal (μ := P.map (fun ω => l (F.coords W ω)))
    (ContinuousLinearMap.id ℝ ℝ)
  have e0 : ((ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ) : ℝ → ℝ) = id := rfl
  rw [e0, Measure.map_id, integral_map hlm (by fun_prop), variance_id_map hlm] at hk
  have hv' : Var[fun ω => l (F.coords W ω); P] = ∑ a, l (b a) ^ 2 := by
    rw [variance_of_integral_eq_zero hlm hm, hv]
  rw [hv'] at hk
  refine Eq.trans ?_ (hk.trans ?_)
  · rfl
  · congr 1

end final

end OMA.P_arxiv_2608_24702_c2

open OMA.P_arxiv_2608_24702_c2 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_24702_c2.main := by
  intro p hp k hk
  obtain ⟨C, hC0, hC⟩ := alg2 (KK p) (KK_pos p) k
  refine ⟨1 + k * C.toNNReal, ?_⟩
  intro H _ _ _ V _ _ _ Ξ _ P _ W hW F
  obtain ⟨n, b, hb⟩ := exists_b F.h
  obtain ⟨hcm, hGB⟩ := law P W hW F b hb
  set q := ENNReal.ofReal p with hq
  have hqt : q ≠ ⊤ := ENNReal.ofReal_ne_top
  let a : ℕ → ℝ≥0∞ := fun j => eLpNorm (Nrm b j F.f) q (P.map (F.coords W))
  have hfin : ∀ j, a j ≠ ⊤ := fun j => (Nrm_fin hGB q hqt j F.f F.smooth).1
  have hD : ∀ j, eLpNorm (F.normD W j) q P = a j := by
    intro j
    have h1 := eLpNorm_map_measure (p := q) (Nrm_fin hGB q hqt j F.f F.smooth).2.aestronglyMeasurable hcm
    refine Eq.trans ?_ h1.symm
    congr 1
    ext ω
    exact normD_eq F W b hb j ω
  have h0 : eLpNorm (F.eval W) q P = a 0 := by
    have h1 := eLpNorm_map_measure (p := q) (Nrm_fin hGB q hqt 0 F.f F.smooth).2.aestronglyMeasurable hcm
    refine Eq.trans ?_ h1.symm
    exact (eLpNorm_norm (F.eval W)).symm
  have hj : ∀ j ≤ k, a j ≤ C.toNNReal * (a 0 + a k) := by
    intro j hj
    have h1 := hC (fun j => (a j).toReal) (fun j => ENNReal.toReal_nonneg)
      (fun j φ hφ hφ1 => Nrm_interp hGB p hp φ hφ hφ1 j F.f F.smooth) j hj
    have h2 := ENNReal.ofReal_le_ofReal h1
    rw [ENNReal.ofReal_toReal (hfin j), ENNReal.ofReal_mul hC0,
      ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (hfin 0), ENNReal.ofReal_toReal (hfin k)] at h2
    exact h2
  unfold Cylindrical.graphNorm Cylindrical.fullNorm
  rw [← hq, h0]
  simp_rw [hD]
  constructor
  · gcongr
    exact Finset.single_le_sum (f := a) (fun _ _ => bot_le) (Finset.mem_Icc.2 ⟨by omega, le_rfl⟩)
  · calc a 0 + ∑ j ∈ Finset.Icc 1 k, a j
        ≤ (a 0 + a k) + ∑ j ∈ Finset.Icc 1 k, (C.toNNReal : ℝ≥0∞) * (a 0 + a k) := by
          gcongr with j hj'
          · exact le_self_add
          · exact hj j (Finset.mem_Icc.1 hj').2
      _ = _ := by
          rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
          push_cast
          ring
