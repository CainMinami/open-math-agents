import OMAStatements.S_mo_338869_c2

open MeasureTheory ProbabilityTheory Filter
open scoped Topology RealInnerProductSpace ENNReal NNReal
open OMA.S_mo_338869_c2

noncomputable section
namespace GinibreProof

abbrev γ := gaussianReal 0 1
abbrev samples := Measure.infinitePi (fun _ : ℕ => γ)
abbrev normals (n : ℕ) := Measure.pi fun _ : Idx n => γ

lemma second : ∫ x : ℝ, x ^ 2 ∂γ = 1 := by
  rw [← variance_of_integral_eq_zero (X := fun x : ℝ => x) (by fun_prop)
      (by simp [γ, integral_id_gaussianReal])]
  simp [γ, variance_fun_id_gaussianReal]

lemma squareLp : MemLp (fun x : ℝ => x^2) 2 γ := by
  rw [memLp_two_iff_integrable_sq (by fun_prop)]
  have h : MemLp (id : ℝ → ℝ) (↑(4 : ℕ)) γ := IsGaussian.memLp_id _ _ (by simp)
  simpa [← pow_mul, Real.norm_eq_abs, even_two, Even.pow_abs (by decide : Even 4)]
    using h.integrable_norm_pow (by decide)

lemma variance_ne : Var[fun x : ℝ => x^2; γ] ≠ 0 := by
  let : Measure.IsOpenPosMeasure γ :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  intro h
  have ha := ae_eq_integral_of_variance_eq_zero squareLp h
  rw [second] at ha
  have he : (fun x : ℝ => x^2) = fun _ => (1 : ℝ) :=
    Measure.eq_of_ae_eq (μ := γ) ha (by fun_prop) continuous_const
  simpa using congrFun he 0

lemma half {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal 0 v).real (Set.Ioi 0) = 1 / 2 := by
  let μ := gaussianReal 0 v
  let : NullSingletonClass μ := nullSingletonClass_gaussianReal hv
  have h : μ (Set.Iio 0) = μ (Set.Ioi 0) := by
    have e : μ.map (fun x => -x) = μ := by simp [μ, gaussianReal_map_neg]
    conv_rhs => rw [← e, Measure.map_apply (by fun_prop) measurableSet_Ioi]
    simp
  have h' : μ.real (Set.Ioi 0)ᶜ = μ.real (Set.Ioi 0) := by
    rw [Set.compl_Ioi, measureReal_def, measureReal_def, ← measure_congr Iio_ae_eq_Iic, h]
  rw [probReal_compl_eq_one_sub measurableSet_Ioi] at h'
  change μ.real _ = _
  linarith

abbrev varianceSq := Var[fun x : ℝ => x^2; γ].toNNReal
abbrev limitLaw := gaussianReal 0 varianceSq

lemma var_pos : varianceSq ≠ 0 :=
  (Real.toNNReal_pos.mpr (lt_of_le_of_ne (variance_nonneg _ _) variance_ne.symm)).ne'

def fluct (n : ℕ) (u : Idx n → ℝ) : ℝ :=
  (Real.sqrt n)⁻¹ * ((∑ i, (u i)^2) - n)

/-- 对独立标准高斯变量的平方先中心化再求和，应用中心极限定理。 -/
lemma clt_set (S : Set ℝ) (hS : MeasurableSet S) (hf : limitLaw (frontier S) = 0) :
    Tendsto (fun n => (normals n).real (fluct n ⁻¹' S)) atTop (𝓝 (limitLaw.real S)) := by
  let X := fun (i : ℕ) (w : ℕ → ℝ) => (w i)^2
  have d (i : ℕ) : IdentDistrib (X i) (fun x : ℝ => x^2) samples γ :=
    ((measurePreserving_eval_infinitePi (fun _ : ℕ => γ) i).hasLaw.identDistrib
      HasLaw.id).comp (u := fun x : ℝ => x^2) (by fun_prop)
  have hi : iIndepFun X samples :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (x : ℝ) => x^2) (by fun_prop)
  have law : HasLaw id (gaussianReal 0 Var[X 0; samples].toNNReal) limitLaw := by
    rw [(d 0).variance_eq]
    exact HasLaw.id
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub law
    ((d 0).memLp_iff.mpr squareLp) hi (fun i => (d i).trans (d 0).symm)
  have t := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    h.tendsto (E := S) (by simpa only [ProbabilityMeasure.coe_mk, Measure.map_id] using hf)
  simp only [ProbabilityMeasure.coe_mk, Measure.map_id] at t
  apply ((ENNReal.tendsto_toReal (measure_ne_top limitLaw S)).comp t).congr'
  filter_upwards with n
  simp only [Function.comp_apply, measureReal_def]
  have hr : MeasurePreserving (Finset.range n).restrict samples (normals n) :=
    ⟨by fun_prop, Measure.infinitePi_map_restrict _⟩
  have hm : Measurable (fluct n) := by unfold fluct; fun_prop
  rw [Measure.map_apply (by unfold X; fun_prop) hS, (d 0).integral_eq, second,
    ← hr.measure_preimage (hm hS).nullMeasurableSet]
  apply congrArg ENNReal.toReal
  apply congrArg samples
  ext w
  simp only [Set.mem_preimage, X, fluct, mul_one]
  rw [← Finset.sum_attach]
  rfl

lemma clt : Tendsto (fun n : ℕ => (normals n).real
    {u | (n : ℝ) < ∑ i, (u i)^2}) atTop (𝓝 (1/2 : ℝ)) := by
  have : NullSingletonClass limitLaw := nullSingletonClass_gaussianReal var_pos
  rw [← half var_pos]
  apply (clt_set (Set.Ioi 0) measurableSet_Ioi (by simp)).congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  apply congrArg (normals n).real
  ext u
  simp [fluct, mul_pos_iff_of_pos_left (by positivity : 0 < (Real.sqrt n)⁻¹), sub_pos]

lemma contScaled (n : ℕ) : Continuous (scaled n) := by
  have h := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Idx n)).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  have ht : Continuous (fun G : Rows n => Matrix.of (fun i j => G i j)) := by
    apply continuous_matrix
    intro i j
    simp only [Matrix.of_apply]
    fun_prop
  exact (continuous_const (y := (Real.sqrt n)⁻¹)).smul (h.comp ht)

lemma projection {n : ℕ} (x : Vec n) (hx : ‖x‖ = 1) :
    MeasurePreserving (fun G : Rows n => fun i => ⟪x, G i⟫) (gin n) (normals n) := by
  refine measurePreserving_pi _ _ (f := fun _ => (innerSL ℝ x : Vec n →L[ℝ] ℝ)) fun _ => ?_
  refine ⟨by fun_prop, ?_⟩
  rw [IsGaussian.map_eq_gaussianReal, integral_strongDual_stdGaussian, variance_dual_stdGaussian]
  simp [innerSL_apply_norm, hx, γ]

lemma action {n : ℕ} (x : Vec n) (G : Rows n) :
    scaled n G x = (Real.sqrt n)⁻¹ • WithLp.toLp 2 (fun i => ⟪x, G i⟫) := by
  rfl

lemma expand {n : ℕ} (hn : 0 < n) (x : Vec n) (hx : ‖x‖ = 1) :
    gin n {G | 1 < ‖scaled n G x‖} =
    normals n {u | (n : ℝ) < ∑ i, (u i)^2} := by
  let S := {u : Idx n → ℝ | (n : ℝ) < ∑ i, (u i)^2}
  have hs : MeasurableSet S := measurableSet_lt measurable_const (by fun_prop)
  have h := (projection x hx).measure_preimage hs.nullMeasurableSet
  convert h using 2
  · ext G
    rw [Set.mem_ofPred_eq, action, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      inv_mul_eq_div, one_lt_div (by positivity)]
    change _ ↔ (n : ℝ) < ∑ i, ⟪x, G i⟫^2
    rw [Real.sqrt_lt (by positivity) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq]

lemma sphere (σ : (n : ℕ) → Measure (Vec n)) (hσ : ∀ n, IsProbabilityMeasure (σ n))
    (hu : ∀ n, 0 < n → ∀ᵐ x ∂σ n, ‖x‖ = 1) :
    Tendsto (fun n => ((σ n).prod (gin n)).real
      {p | 1 < ‖scaled n p.2 p.1‖}) atTop (𝓝 (1/2 : ℝ)) := by
  apply clt.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have := hσ n
  have hc : Continuous (fun p : Vec n × Rows n => scaled n p.2 p.1) :=
    ((contScaled n).comp continuous_snd).clm_apply continuous_fst
  rw [measureReal_def, measureReal_def, Measure.prod_apply (measurableSet_lt
    measurable_const hc.norm.measurable)]
  congr 1
  symm
  calc
    _ = ∫⁻ _ : Vec n, normals n {u | (n : ℝ) < ∑ i, (u i)^2} ∂σ n := by
      apply lintegral_congr_ae
      filter_upwards [hu n hn] with x hx
      exact expand hn x hx
    _ = _ := by simp

def radius (n : ℕ) (u : Idx n → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 u : Vec n)‖ / Real.sqrt n

lemma radius_cont (n : ℕ) : Continuous (radius n) := by unfold radius; fun_prop

lemma radius_nn {n : ℕ} (u : Idx n → ℝ) : 0 ≤ radius n u := by
  unfold radius
  positivity

def rate (n : ℕ) : ℝ≥0∞ := ∫⁻ u, ENNReal.ofReal (radius n u) ∂normals n

def gap (n : ℕ) (u : Idx n → ℝ) := radius n u ^ 2 + 1 - 2 * radius n u

lemma gap_nn {n : ℕ} (u : Idx n → ℝ) : 0 ≤ gap n u := by
  unfold gap
  nlinarith [sq_nonneg (radius n u - 1)]

lemma radius_sq {n : ℕ} (u : Idx n → ℝ) :
    radius n u ^ 2 = (∑ i, (u i)^2) / (n : ℝ) := by
  rw [radius, div_pow, Real.sq_sqrt (by positivity), EuclideanSpace.real_norm_sq_eq]

lemma moments {n : ℕ} (hn : 0 < n) :
    Integrable (gap n) (normals n) ∧ rate n ≠ ∞ ∧
      (∫ u, gap n u ∂normals n) = 2 - 2 * (rate n).toReal := by
  have hi (i : Idx n) : Integrable (fun u : Idx n → ℝ => (u i)^2) (normals n) :=
    integrable_comp_eval (μ := fun _ : Idx n => γ) (i := i) (f := fun x : ℝ => x^2)
      (IsGaussian.memLp_two_id (μ := γ)).integrable_sq
  have hsq : Integrable (fun u => radius n u ^ 2) (normals n) := by
    simp_rw [radius_sq]
    exact (integrable_finsetSum _ (fun i _ => hi i)).div_const _
  have m : (∫ u, radius n u ^ 2 ∂normals n) = 1 := by
    simp_rw [radius_sq]
    rw [integral_div, integral_finsetSum _ (fun i _ => hi i)]
    have h (i : Idx n) : (∫ u : Idx n → ℝ, (u i)^2 ∂normals n) = 1 := by
      rw [integral_comp_eval (μ := fun _ : Idx n => γ) (i := i) (f := fun x : ℝ => x^2) (by fun_prop), second]
    simp [h, Idx, hn.ne']
  have hi' : Integrable (radius n) (normals n) :=
    ((memLp_two_iff_integrable_sq (radius_cont n).aestronglyMeasurable).mpr hsq).integrable
      (by norm_num)
  have hsum : Integrable (fun u => radius n u ^ 2 + 1) (normals n) :=
    hsq.add (integrable_const _)
  rw [rate, ← ofReal_integral_eq_lintegral_ofReal hi' (ae_of_all _ radius_nn)]
  refine ⟨hsum.sub (hi'.const_mul 2), ENNReal.ofReal_ne_top, ?_⟩
  unfold gap
  rw [integral_sub hsum (hi'.const_mul 2), integral_add hsq (integrable_const _),
    m, integral_const, probReal_univ, one_smul, integral_const_mul,
    ENNReal.toReal_ofReal (integral_nonneg radius_nn)]
  ring

/-- 单步长度倍率的二阶矩等于 1，一阶矩严格小于 1。 -/
lemma rate_lt {n : ℕ} (hn : 0 < n) : rate n < 1 := by
  have hgauss : Measure.IsOpenPosMeasure γ :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  obtain ⟨hd,hfin,he⟩ := moments hn
  have hc : Continuous (gap n) := by
    have := radius_cont n
    unfold gap
    fun_prop
  have hp := integral_pos_of_integrable_nonneg_nonzero (x := 0) hc hd gap_nn
    (by simp [gap, radius])
  rw [he] at hp
  rw [← ENNReal.toReal_lt_toReal hfin ENNReal.one_ne_top, ENNReal.toReal_one]
  linarith

lemma gap_lower {n : ℕ} (hn : 0 < n) (u : Idx n → ℝ) (hu : fluct n u < -1) :
    1 / (4 * n : ℝ) ≤ gap n u := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 < Real.sqrt n := by positivity
  have he : fluct n u = Real.sqrt n * (radius n u ^ 2 - 1) := by
    rw [fluct, radius_sq]
    field_simp
    rw [Real.sq_sqrt hn'.le]
  rw [he] at hu
  have ht : 1 ≤ 2 * Real.sqrt n * (1 - radius n u) := by
    nlinarith [mul_nonneg hs.le (sq_nonneg (1 - radius n u))]
  have hb := pow_le_pow_left₀ (by norm_num) ht 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hn'.le] at hb
  rw [div_le_iff₀ (by positivity), gap]
  linarith

/-- 用标准化平方和小于 −1 的事件估计一阶矩与 1 的差，得到与维数有关的收缩率。 -/
lemma rate_bound : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, (rate n).toReal ≤ 1 - c / n := by
  let S := Set.Iio (-1 : ℝ)
  have : NullSingletonClass limitLaw := nullSingletonClass_gaussianReal var_pos
  have hpos : Measure.IsOpenPosMeasure limitLaw :=
    (gaussianReal_absolutelyContinuous' 0 var_pos).isOpenPosMeasure
  have hp : 0 < limitLaw.real S := ENNReal.toReal_pos
    (isOpen_Iio.measure_ne_zero _ ⟨-2, by norm_num⟩) (measure_ne_top _ _)
  refine ⟨limitLaw.real S / 16, by positivity, ?_⟩
  have t := clt_set S measurableSet_Iio (by simp [S])
  filter_upwards [eventually_gt_atTop 0, t.eventually (lt_mem_nhds (half_lt_self hp))] with n hn ht
  have hsub : fluct n ⁻¹' S ⊆ {u | 1 / (4 * n : ℝ) ≤ gap n u} :=
    fun u hu => gap_lower hn u hu
  have hmeas := (show limitLaw.real S / 2 < (normals n).real (fluct n ⁻¹' S) from ht).le.trans
    (measureReal_mono hsub)
  have hb := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ gap_nn) (moments hn).1
    (1 / (4 * n : ℝ))
  rw [(moments hn).2.2] at hb
  have hk := (mul_le_mul_of_nonneg_left hmeas (by positivity : 0 ≤ 1 / (4 * n : ℝ))).trans hb
  linarith [show 1 / (4 * n : ℝ) * (limitLaw.real S / 2) =
    2 * (limitLaw.real S / 16 / n) by ring]

lemma mean_step (n : ℕ) (x : Vec n) :
    (∫⁻ G, ‖scaled n G x‖ₑ ∂gin n) = rate n * ‖x‖ₑ := by
  have unit (y : Vec n) (hy : ‖y‖ = 1) : (∫⁻ G, ‖scaled n G y‖ₑ ∂gin n) = rate n := by
    rw [rate, ← (projection y hy).lintegral_comp (radius_cont n).measurable.ennreal_ofReal]
    apply lintegral_congr
    intro G
    rw [← ofReal_norm, action, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by positivity), inv_mul_eq_div]
    rfl
  by_cases hx : x = 0
  · simp [hx]
  let y := ‖x‖⁻¹ • x
  have hy : ‖y‖ = 1 := norm_smul_inv_norm hx
  have e : x = ‖x‖ • y := (smul_inv_smul₀ (norm_ne_zero_iff.mpr hx) x).symm
  conv_lhs => rw [e]
  simp_rw [map_smul, enorm_smul, enorm_norm]
  have hm : Measurable (fun G => ‖scaled n G y‖ₑ) :=
    ((contScaled n).clm_apply continuous_const).measurable.enorm
  rw [lintegral_const_mul _ hm, unit y hy, mul_comm]


section Iteration

variable {α X : Type} [MeasurableSpace α] [MeasurableSpace X]

abbrev iid (μ : Measure α) [IsProbabilityMeasure μ] :=
  Measure.infinitePi fun _ : ℕ => μ

/-- 固定由前 k 次抽取确定的状态，先对下一次独立抽取积分。 -/
lemma fresh [Inhabited α] (μ : Measure α) [IsProbabilityMeasure μ] (k : ℕ)
    (F : (ℕ → α) → X) (hm : Measurable F)
    (hp : ∀ a b, (∀ i < k, a i = b i) → F a = F b)
    (g : X × α → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ ω, g (F ω, ω k) ∂iid μ) = ∫⁻ ω, ∫⁻ a, g (F ω, a) ∂μ ∂iid μ := by
  let pad : (Idx k → α) → ℕ → α := fun t i =>
    if h : i ∈ Finset.range k then t ⟨i,h⟩ else default
  have hpad : Measurable pad := by
    apply measurable_pi_lambda
    intro i
    by_cases h : i ∈ Finset.range k
    · simp only [pad, dif_pos h]
      exact measurable_pi_apply _
    · simp only [pad, dif_neg h]
      exact measurable_const
  have hi : iIndepFun (fun i (ω : ℕ → α) => ω i) (iid μ) :=
    iIndepFun_infinitePi (X := fun (_ : ℕ) (x : α) => x) (by fun_prop)
  have h := hi.indepFun_finset (Finset.range k) {k} (by simp) (by fun_prop)
  have he : (F ∘ pad) ∘ (fun ω : ℕ → α => fun i : Idx k => ω i) = F := by
    funext ω
    apply hp
    intro i hi
    simp [pad, hi]
  have hind : IndepFun F (fun ω : ℕ → α => ω k) (iid μ) := by
    have hh := h.comp (hm.comp hpad)
      (measurable_pi_apply (⟨k, by simp⟩ : ↥({k} : Finset ℕ)))
    rw [he] at hh
    exact hh
  have heq := hind.map_prod_eq_prod_map_map hm.aemeasurable (measurable_pi_apply k).aemeasurable
  rw [Measure.infinitePi_map_eval] at heq
  rw [← lintegral_map hg (hm.prodMk (measurable_pi_apply k)), heq,
    lintegral_prod g hg.aemeasurable, lintegral_map _ hm]
  exact hg.lintegral_prod_right'

lemma decay {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (Y : ℕ → Ω → ℝ≥0∞) (hm : ∀ k, Measurable (Y k))
    {C r : ℝ≥0∞} (hC : C ≠ ∞) (hr : r < 1)
    (hb : ∀ k, (∫⁻ ω, Y k ω ∂P) ≤ C * r^k) :
    ∀ᵐ ω ∂P, Tendsto (fun k => Y k ω) atTop (𝓝 0) := by
  have hf : (∫⁻ ω, ∑' k, Y k ω ∂P) < ∞ := by
    rw [lintegral_tsum (fun k => (hm k).aemeasurable)]
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum hb) ?_
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
    exact ENNReal.mul_lt_top hC.lt_top (ENNReal.inv_lt_top.mpr (tsub_pos_of_lt hr))
  filter_upwards [ae_lt_top (Measurable.tsum hm) hf.ne] with ω h
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top h.ne

end Iteration

lemma pfx {ι α : Type} [Fintype ι] (A : α → EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι)
    (k : ℕ) (a b : ℕ → α) (h : ∀ i < k, a i = b i) : product A a k = product A b k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [product, product, h k (by omega), ih (fun i hi => h i (by omega))]

lemma contProd (n k : ℕ) : Continuous fun ω => product (scaled n) ω k := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    simp only [product]
    exact ((contScaled n).comp (continuous_apply k)).mul ih

lemma avg_vec (n k : ℕ) (x : Vec n) (hx : ‖x‖ = 1) :
    (∫⁻ ω, ‖product (scaled n) ω k x‖ₑ ∂iid (gin n)) = rate n ^ k := by
  induction k with
  | zero => simp [product, ← ofReal_norm, hx]
  | succ k ih =>
    let F := fun ω => product (scaled n) ω k x
    let g := fun p : Vec n × Rows n => ‖scaled n p.2 p.1‖ₑ
    have hm : Measurable F := ((contProd n k).clm_apply continuous_const).measurable
    have hg : Measurable g :=
      (((contScaled n).comp continuous_snd).clm_apply continuous_fst).measurable.enorm
    change (∫⁻ ω, g (F ω, ω k) ∂iid (gin n)) = _
    rw [fresh _ k F hm (fun a b h => by unfold F; rw [pfx _ k a b h]) g hg]
    simp only [g, mean_step]
    rw [lintegral_const_mul _ hm.enorm, pow_succ', ← ih]

lemma op_bound {n : ℕ} (T : Vec n →L[ℝ] Vec n) :
    ‖T‖ₑ ≤ ∑ i, ‖T (EuclideanSpace.basisFun (Idx n) ℝ i)‖ₑ := by
  let b := EuclideanSpace.basisFun (Idx n) ℝ
  have h : ‖T‖ ≤ ∑ i, ‖T (b i)‖ := by
    apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
    intro x hx
    conv_lhs => rw [← b.sum_repr x, map_sum]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [map_smul, norm_smul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    exact (PiLp.norm_apply_le (b.repr x) i).trans (by simp [hx])
  simpa only [ENNReal.ofReal_sum_of_nonneg (fun _ _ => norm_nonneg _), ofReal_norm]
    using ENNReal.ofReal_le_ofReal h

lemma avg_op (n k : ℕ) :
    (∫⁻ ω, ‖product (scaled n) ω k‖ₑ ∂iid (gin n)) ≤ (n : ℝ≥0∞) * rate n ^ k := by
  let b := EuclideanSpace.basisFun (Idx n) ℝ
  refine (lintegral_mono fun ω => op_bound (product (scaled n) ω k)).trans ?_
  rw [lintegral_finsetSum _ (fun i _ =>
    ((contProd n k).clm_apply (continuous_const (y := b i))).measurable.enorm)]
  simp_rw [avg_vec n k _ (b.orthonormal.1 _)]
  simp [Idx]

lemma long_prod {n : ℕ} (hn : 0 < n) :
    ∀ᵐ ω ∂iid (gin n), Tendsto (fun k => ‖product (scaled n) ω k‖) atTop (𝓝 0) := by
  have h := decay (fun k ω => ‖product (scaled n) ω k‖ₑ)
    (fun k => (contProd n k).measurable.enorm) (by finiteness) (rate_lt hn) (avg_op n)
  filter_upwards [h] with ω hω
  simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hω

lemma eps_delta {n : ℕ} (hn : 0 < n) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ k in atTop, (iid (gin n)).real {ω | ε ≤ ‖product (scaled n) ω k‖} < δ := by
  have h : TendstoInMeasure (iid (gin n)) (fun k ω => ‖product (scaled n) ω k‖)
      atTop (fun _ => 0) :=
    tendstoInMeasure_of_tendsto_ae (fun k => (contProd n k).norm.aestronglyMeasurable)
      (long_prod hn)
  simpa using ((tendstoInMeasure_iff_measureReal_norm.mp h ε hε).eventually (gt_mem_nhds hδ))

/-! 严格谱反例由两种剪切与 90 度旋转的张量积构成。
剪切的对角元素为 3/4。每次等概率独立选择剪切方向后，
正坐标和的倒数的条件期望最多为原来的 9/10。 -/

def shear (b : Bool) (x : ℝ × ℝ) : ℝ × ℝ :=
  if b then (3/4*x.1, 3/4*x.2 + 6*x.1) else (3/4*x.1 + 6*x.2, 3/4*x.2)

def path (ω : ℕ → Bool) : ℕ → ℝ × ℝ
  | 0 => (1,1)
  | k+1 => shear (ω k) (path ω k)

def weight (x : ℝ × ℝ) := ENNReal.ofReal (1 / (x.1 + x.2))
abbrev coin := (PMF.uniformOfFintype Bool).toMeasure

lemma path_pos (ω : ℕ → Bool) (k : ℕ) : 0 < (path ω k).1 ∧ 0 < (path ω k).2 := by
  induction k with
  | zero => simp [path]
  | succ k ih =>
    obtain ⟨h1,h2⟩ := ih
    rw [path]
    cases ω k <;> simp only [shear, Bool.false_eq_true, if_false, if_true] <;>
      constructor <;> positivity

lemma shear_meas : Measurable (fun p : (ℝ × ℝ) × Bool => shear p.2 p.1) := by
  unfold shear
  apply Measurable.ite (measurableSet_eq_fun measurable_snd measurable_const) <;> fun_prop

lemma path_meas (k : ℕ) : Measurable (fun ω => path ω k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih => exact shear_meas.comp (ih.prodMk (measurable_pi_apply k))

lemma path_pfx (k : ℕ) (a b : ℕ → Bool) (h : ∀ i < k, a i = b i) : path a k = path b k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [path, path, h k (by omega), ih (fun i hi => h i (by omega))]

lemma weight_meas : Measurable weight := by unfold weight; fun_prop

lemma contract_inv (x : ℝ × ℝ) (hx : 0 < x.1) (hy : 0 < x.2) :
    (∫⁻ b, weight (shear b x) ∂coin) ≤ ENNReal.ofReal (9/10) * weight x := by
  have h0 (b : Bool) : coin {b} = ENNReal.ofReal (1/2) := by
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.uniformOfFintype_apply]
    norm_num [ENNReal.ofReal_div_of_pos]
  rw [lintegral_fintype, Fintype.sum_bool, h0, h0]
  simp only [weight, shear, Bool.false_eq_true, if_true, if_false]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  field_simp
  nlinarith [sq_nonneg x.1, sq_nonneg x.2, mul_pos hx hy]

lemma weight_bound (k : ℕ) :
    (∫⁻ ω, weight (path ω k) ∂coins) ≤ 1 * ENNReal.ofReal (9/10) ^ k := by
  induction k with
  | zero =>
    simp only [path, lintegral_const, measure_univ, mul_one, pow_zero]
    rw [weight, ENNReal.ofReal_le_one]
    norm_num
  | succ k ih =>
    let g := fun p : (ℝ × ℝ) × Bool => weight (shear p.2 p.1)
    change (∫⁻ ω, g (path ω k, ω k) ∂iid coin) ≤ _
    rw [fresh coin k _ (path_meas k) (path_pfx k) g (weight_meas.comp shear_meas)]
    refine (lintegral_mono fun ω =>
      contract_inv (path ω k) (path_pos ω k).1 (path_pos ω k).2).trans ?_
    have hm : Measurable (fun ω => weight (path ω k)) := weight_meas.comp (path_meas k)
    rw [lintegral_const_mul _ hm, pow_succ', one_mul]
    rw [one_mul] at ih
    exact mul_le_mul_of_nonneg_left ih bot_le


lemma path_growth :
    ∀ᵐ ω ∂coins, Tendsto (fun k => (path ω k).1 + (path ω k).2) atTop atTop := by
  have h := decay (fun k ω => weight (path ω k))
    (fun k => weight_meas.comp (path_meas k)) (by finiteness)
    (ENNReal.ofReal_lt_one.mpr (by norm_num : (9:ℝ)/10 < 1)) weight_bound
  filter_upwards [h] with ω hω
  have hp (k : ℕ) := add_pos (path_pos ω k).1 (path_pos ω k).2
  have ht : Tendsto (fun k => ((path ω k).1 + (path ω k).2)⁻¹) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall fun k => inv_pos.mpr (hp k)⟩
    simpa [Function.comp_def, weight, one_div, ENNReal.toReal_ofReal (inv_pos.mpr (hp _)).le]
      using (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hω
  simpa [Function.comp_def] using tendsto_inv_nhdsGT_zero.comp ht

def mat (m : ℕ) (b : Bool) : Matrix (Block m) (Block m) ℝ :=
  Matrix.of fun i j =>
    (if j = (i.1, !i.2.1, i.2.2) then (if i.2.1 then -3/4 else 3/4) else 0) +
    (if j = (!i.1, !i.2.1, i.2.2) then
      (if i.1 = b then (if i.2.1 then -6 else 6) else 0) else 0)

lemma distinct (m : ℕ) : mat m false ≠ mat m true := by
  intro h
  have hh := congrArg (fun M : Matrix (Block m) (Block m) ℝ =>
    M (false, false, 0) (true, true, 0)) h
  norm_num [mat] at hh

lemma calc_row {m : ℕ} (b i t : Bool) (l : Fin (m+1)) (v : Block m → ℝ) :
    (mat m b).mulVec v (i,t,l) =
      (if t then -3/4 else 3/4) * v (i,!t,l) +
      (if i = b then (if t then -6 else 6) else 0) * v (!i,!t,l) := by
  simp [mat, Matrix.mulVec, dotProduct, add_mul, ite_mul, Finset.sum_add_distrib]

lemma calc_rowC {m : ℕ} (b i t : Bool) (l : Fin (m+1)) (v : Block m → ℂ) :
    ((mat m b).map (algebraMap ℝ ℂ)).mulVec v (i,t,l) =
      (if t then -3/4 else 3/4) * v (i,!t,l) +
      (if i = b then (if t then -6 else 6) else 0) * v (!i,!t,l) := by
  have hf (p : Prop) [Decidable p] (x y : ℝ) :
      algebraMap ℝ ℂ (if p then x else y) =
      if p then algebraMap ℝ ℂ x else algebraMap ℝ ℂ y := by split <;> rfl
  simp only [mat, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply,
    map_add, hf, map_zero, map_div₀, map_neg, map_ofNat]
  simp [add_mul, ite_mul, Finset.sum_add_distrib]

lemma pair_zero {z : ℂ} (hne : z^2 + 9/16 ≠ 0) (x y : ℂ)
    (h : 3/4 * y = z*x) (h' : -3/4 * x = z*y) : x = 0 ∧ y = 0 := by
  constructor
  · apply (mul_eq_zero.mp (show (z^2 + 9/16)*x = 0 from ?_)).resolve_left hne
    linear_combination -z * h - (3/4) * h'
  · apply (mul_eq_zero.mp (show (z^2 + 9/16)*y = 0 from ?_)).resolve_left hne
    linear_combination (3/4) * h - z * h'

lemma spectrum (m : ℕ) (b : Bool) (z : ℂ)
    (hz : Polynomial.eval z ((mat m b).map (algebraMap ℝ ℂ)).charpoly = 0) :
    z.im ≠ 0 ∧ ‖z‖ < 1 := by
  let M := (mat m b).map (algebraMap ℝ ℂ)
  have he : Module.End.HasEigenvalue M.toLin' z := by
    rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Matrix.charpoly_toLin']
    exact hz
  obtain ⟨v,hv⟩ := he.exists_hasEigenvector
  have e (i t : Bool) (l : Fin (m+1)) := congrFun hv.apply_eq_smul (i,t,l)
  simp only [M, Matrix.toLin'_apply, calc_rowC, Pi.smul_apply, smul_eq_mul] at e
  have hs : z^2 + 9/16 = 0 := by
    by_contra hne
    apply hv.2
    ext ⟨i,t,l⟩
    have h1 := pair_zero hne (v (!b,false,l)) (v (!b,true,l))
      (by simpa using e (!b) false l) (by simpa using e (!b) true l)
    have h2 := pair_zero hne (v (b,false,l)) (v (b,true,l))
      (by simpa [h1] using e b false l) (by simpa [h1] using e b true l)
    cases b <;> cases i <;> cases t <;> simp_all
  have hz' : z^2 = -(9/16) := eq_neg_of_add_eq_zero_left hs
  constructor
  · intro h
    have r := congrArg Complex.re hz'
    norm_num [sq, Complex.mul_re, h] at r
    nlinarith [sq_nonneg z.re]
  · have r := congrArg norm hz'
    rw [norm_pow, norm_neg, norm_div] at r
    norm_num at r
    nlinarith [norm_nonneg z]


abbrev op (m : ℕ) (b : Bool) := Matrix.toEuclideanCLM (𝕜 := ℝ) (mat m b)

/-- 两算子之差是一个带符号置换的 6 倍。 -/
lemma separation (m : ℕ) (x : EuclideanSpace ℝ (Block m)) (hx : ‖x‖ = 1) :
    ‖op m false x - op m true x‖ ^ 2 = 36 := by
  let flip : Block m → Block m := fun i => (!i.1, !i.2.1, i.2.2)
  have hi : Function.Involutive flip := by
    intro i
    simp [flip]
  have hcoord (i : Block m) :
      ((op m false x - op m true x) i) ^ 2 = 36 * (x (flip i))^2 := by
    obtain ⟨i,t,l⟩ := i
    change ((mat m false).mulVec x.ofLp (i,t,l) - (mat m true).mulVec x.ofLp (i,t,l))^2 = _
    rw [calc_row, calc_row]
    cases i <;> cases t <;> simp [flip] <;> ring
  rw [EuclideanSpace.real_norm_sq_eq]
  simp_rw [hcoord]
  have hsum : (∑ i, (x (flip i))^2) = ∑ i, (x i)^2 :=
    Equiv.sum_comp hi.toPerm (fun i => (x i)^2)
  rw [← Finset.mul_sum, hsum, ← EuclideanSpace.real_norm_sq_eq, hx]
  norm_num

lemma strict_one (m : ℕ) (x : EuclideanSpace ℝ (Block m)) (hx : ‖x‖ = 1) :
    1/2 ≤ coin.real {b | 1 < ‖op m b x‖} := by
  have h : ∃ b, 1 < ‖op m b x‖ := by
    by_contra! he
    have hd := (norm_sub_le (op m false x) (op m true x)).trans
      (add_le_add (he false) (he true))
    nlinarith [separation m x hx, norm_nonneg (op m false x - op m true x)]
  obtain ⟨b,hb⟩ := h
  have hc : coin.real {b} = 1/2 := by
    rw [measureReal_def, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply]
    norm_num
  rw [← hc]
  exact measureReal_mono (Set.singleton_subset_iff.mpr hb)

def rot : ℕ → Bool → ℝ
  | 0, _ => 1
  | k+1, t => (if t then -1 else 1) * rot k (!t)

lemma rot_abs (k : ℕ) (t : Bool) : |rot k t| = 1 := by
  induction k generalizing t with
  | zero => simp [rot]
  | succ k ih => cases t <;> simp [rot, ih]

def liftVec (m k : ℕ) (x : ℝ × ℝ) : EuclideanSpace ℝ (Block m) :=
  WithLp.toLp 2 (fun i => (if i.1 then x.2 else x.1) * rot k i.2.1)

lemma lift_step (m k : ℕ) (b : Bool) (x : ℝ × ℝ) :
    op m b (liftVec m k x) = liftVec m (k+1) (shear b x) := by
  ext ⟨i,t,l⟩
  change (mat m b).mulVec (liftVec m k x).ofLp (i,t,l) = _
  rw [calc_row]
  cases i <;> cases t <;> cases b <;> simp [liftVec, rot, shear] <;> ring

lemma lift_path (m k : ℕ) (ω : ℕ → Bool) :
    product (op m) ω k (liftVec m 0 (1,1)) = liftVec m k (path ω k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change op m (ω k) (product (op m) ω k (liftVec m 0 (1,1))) = _
    rw [ih, lift_step, path]

lemma lift_lower (m k : ℕ) (x : ℝ × ℝ) :
    x.1 + x.2 ≤ 2 * ‖liftVec m k x‖ := by
  have h1 := PiLp.norm_apply_le (liftVec m k x) (false, false, 0)
  have h2 := PiLp.norm_apply_le (liftVec m k x) (true, false, 0)
  simp only [liftVec, WithLp.ofLp_toLp, Bool.false_eq_true, if_false, if_true,
    Real.norm_eq_abs, abs_mul, rot_abs, mul_one] at h1 h2
  rw [two_mul]
  exact add_le_add ((le_abs_self _).trans h1) ((le_abs_self _).trans h2)

lemma divergence (m : ℕ) :
    ∀ᵐ ω ∂coins, Tendsto (fun k => ‖product (op m) ω k‖) atTop atTop := by
  filter_upwards [path_growth] with ω hω
  refine tendsto_atTop.2 fun r => ?_
  let u := liftVec m 0 (1,1)
  filter_upwards [hω.eventually (eventually_gt_atTop (2 * (r * ‖u‖)))] with k hk
  have h := lift_lower m k (path ω k)
  rw [← lift_path] at h
  have hk' := hk.trans_le (h.trans
    (mul_le_mul_of_nonneg_left ((product (op m) ω k).le_opNorm u) (by norm_num)))
  exact le_of_not_gt fun hh => (not_lt_of_ge
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh.le (norm_nonneg u))
      (by norm_num))) hk'

end GinibreProof
open GinibreProof

theorem OMA.solution : type_of% @OMA.S_mo_338869_c2.main := by
  refine ⟨sphere, ⟨rate, rate_bound, fun n hn =>
    ⟨rate_lt hn, avg_op n, eps_delta hn, long_prod hn⟩⟩, ?_⟩
  exact fun m => ⟨mat m, distinct m, GinibreProof.spectrum m, strict_one m, divergence m⟩

