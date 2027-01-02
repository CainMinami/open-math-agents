import OMAStatements.S_mo_419053_c2

open OMA.S_mo_419053_c2

namespace OMA.P_mo_419053_c2

open MeasureTheory Set Filter Topology Real
open scoped FourierTransform ENNReal NNReal RealInnerProductSpace

noncomputable section

variable {n : ℕ}

/- 将 mo-419053 中通过缓增分布识别两种 Fourier 变换的论证推广到任意维数。 -/
lemma plancherel_L1_L2 {g : E n → ℂ} (hg1 : Integrable g volume) (hg2 : MemLp g 2 volume) :
    ∫⁻ x : E n, ‖𝓕 g x‖ₑ ^ 2 = ∫⁻ u : E n, ‖g u‖ₑ ^ 2 := by
  let g₂ : Lp (α := E n) ℂ 2 := hg2.toLp g
  let G : Lp (α := E n) ℂ 2 := 𝓕 g₂
  have hG_ae : (G : E n → ℂ) =ᵐ[volume] 𝓕 g := by
    have hcont : Continuous (𝓕 g) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (innerSL ℝ).continuous₂ hg1
    have hloc : LocallyIntegrable (fun x : E n => G x - 𝓕 g x) volume :=
      ((Lp.memLp G).locallyIntegrable one_le_two).sub hcont.locallyIntegrable
    have hzero : (fun x : E n => G x - 𝓕 g x) =ᵐ[volume] 0 := by
      apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc
      intro φ hφ_smooth hφ_cpt
      have hψ_cpt : HasCompactSupport (Complex.ofRealCLM ∘ φ) := hφ_cpt.comp_left rfl
      have hψ_smooth : ContDiff ℝ (⊤ : ℕ∞) (Complex.ofRealCLM ∘ φ) := by fun_prop
      let ψ : SchwartzMap (E n) ℂ := hψ_cpt.toSchwartzMap hψ_smooth
      have hψ_int : Integrable (ψ : E n → ℂ) volume := ψ.integrable
      have h1 : Integrable (fun x : E n => (ψ x) * (G x)) volume := by
        exact (ψ.memLp 2 volume).integrable_mul (Lp.memLp G)
      have h2 : Integrable (fun x : E n => (ψ x) * (𝓕 g x)) volume := by
        have hbd : ∀ x : E n, ‖𝓕 g x‖ ≤ ∫ u : E n, ‖g u‖ := fun x =>
          VectorFourier.norm_fourierIntegral_le_integral_norm Real.fourierChar volume (innerₗ (E n)) g x
        refine (hψ_int.norm.mul_const (∫ u : E n, ‖g u‖)).mono' ?_ (Eventually.of_forall fun x => ?_)
        · exact (ψ.continuous.mul hcont).aestronglyMeasurable
        · rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hbd x) (norm_nonneg _)
      have hsub : (∫ x : E n, φ x • (G x - 𝓕 g x)) =
          (∫ x : E n, ψ x * G x) - (∫ x : E n, ψ x * 𝓕 g x) := by
        have heq : (fun x : E n => φ x • (G x - 𝓕 g x)) =
            fun x : E n => ψ x * G x - ψ x * 𝓕 g x := by
          ext x
          change (φ x : ℂ) * (G x - 𝓕 g x) = (φ x : ℂ) * G x - (φ x : ℂ) * 𝓕 g x
          ring
        rw [heq, integral_sub h1 h2]
      rw [hsub, sub_eq_zero]
      have hLHS : (∫ x : E n, ψ x * G x) = (G : TemperedDistribution (E n) ℂ) ψ := by
        rw [Lp.toTemperedDistribution_apply]
        rfl
      have hF : (G : TemperedDistribution (E n) ℂ) ψ = ∫ u : E n, (𝓕 ψ) u * g u := by
        rw [show (G : TemperedDistribution (E n) ℂ) = 𝓕 (g₂ : TemperedDistribution (E n) ℂ) from
          (Lp.fourier_toTemperedDistribution_eq g₂).symm]
        rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
        apply integral_congr_ae
        filter_upwards [hg2.coeFn_toLp] with u hu
        simp [g₂, hu, smul_eq_mul]
      have hflip : (∫ u : E n, (𝓕 ψ) u * g u) = ∫ x : E n, ψ x * 𝓕 g x := by
        have h := VectorFourier.integral_fourierIntegral_smul_eq_flip
          (e := Real.fourierChar) (μ := volume) (ν := volume) (L := innerₗ (E n))
          (f := (ψ : E n → ℂ)) (g := g)
          Real.continuous_fourierChar (innerSL ℝ).continuous₂ hψ_int hg1
        rw [flip_innerₗ] at h
        simp only [SchwartzMap.fourier_coe]
        simpa [smul_eq_mul, VectorFourier.fourierIntegral, Real.fourier_eq] using h
      rw [hLHS, hF, hflip]
    filter_upwards [hzero] with x hx
    exact sub_eq_zero.mp hx
  have hnorm : eLpNorm (G : E n → ℂ) 2 volume = eLpNorm g 2 volume := by
    have h1 : ‖G‖ = ‖g₂‖ := Lp.norm_fourier_eq g₂
    rw [Lp.norm_def, Lp.norm_def] at h1
    have h2 : eLpNorm (G : E n → ℂ) 2 volume = eLpNorm (g₂ : E n → ℂ) 2 volume := by
      exact ENNReal.toReal_eq_toReal_iff' (Lp.eLpNorm_ne_top G) (Lp.eLpNorm_ne_top g₂) |>.mp h1
    rw [h2]
    exact eLpNorm_congr_ae hg2.coeFn_toLp
  have heq_eLp : eLpNorm (𝓕 g) 2 volume = eLpNorm g 2 volume := by
    rw [← eLpNorm_congr_ae hG_ae, hnorm]
  have hrpow : ∀ h : E n → ℂ, (eLpNorm h 2 volume) ^ (2 : ℝ) = ∫⁻ x : E n, ‖h x‖ₑ ^ 2 := by
    intro h
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat, one_div]
    rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num), ENNReal.rpow_one]
    congr 1
    ext x
    norm_cast
  rw [← hrpow (𝓕 g), ← hrpow g, heq_eLp]

lemma weight_lintegral_lt_top {s : ℝ} (hs : 1 / 2 < s) :
    ∫⁻ y : ℝ, ENNReal.ofReal ((1 + y ^ 2) ^ (-s)) < ⊤ := by
  have hint : Integrable (fun y : ℝ => ((1 : ℝ) + ‖y‖ ^ 2) ^ (-(2 * s) / 2)) volume := by
    apply integrable_rpow_neg_one_add_norm_sq
    simp only [Module.finrank_self, Nat.cast_one]
    linarith
  have hcongr : (fun y : ℝ => ENNReal.ofReal ((1 + y ^ 2) ^ (-s))) =
      fun y : ℝ => ‖((1 : ℝ) + ‖y‖ ^ 2) ^ (-(2 * s) / 2)‖ₑ := by
    ext y
    have hnonneg : 0 ≤ (1 + y ^ 2) ^ (-s) := by positivity
    rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
    congr 1
    rw [Real.norm_eq_abs, sq_abs]
    congr 1
    ring
  rw [hcongr]
  exact hint.2

lemma height_cont : Continuous (height (n := n)) := by
  unfold height
  fun_prop

lemma height_nonneg (y : E n) : 0 ≤ height y := Real.sqrt_nonneg _

lemma height_le (y : E n) : height y ≤ 1 :=
  Real.sqrt_le_one.mpr (sub_le_self _ (sq_nonneg _))

lemma density_meas : Measurable (fun y : E n => ENNReal.ofReal (height y)) :=
  height_cont.measurable.ennreal_ofReal

lemma height_integrable : Integrable (height (n := n)) volume := by
  apply height_cont.integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : E n) 1)
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  exact hy (Real.sqrt_eq_zero_of_nonpos (by nlinarith))

instance patch_finite (a : Patch n) : IsFiniteMeasure (patchMeasure a) := by
  have := isFiniteMeasure_withDensity_ofReal (height_integrable (n := n)).hasFiniteIntegral
  unfold patchMeasure
  infer_instance

def signedHeight (a : Patch n) (y : E n) : ℝ :=
  if a.2 then height y else -height y

lemma signedHeight_cont (a : Patch n) : Continuous (signedHeight a) := by
  unfold signedHeight
  split_ifs
  · exact height_cont
  · exact height_cont.neg

lemma graph_cont (a : Patch n) : Continuous (graphPoint a) :=
  (frame a.1).continuous.comp ((WithLp.prod_continuous_toLp 2 (E n) ℝ).comp
    (continuous_id.prodMk (signedHeight_cont a)))

def phase (r : ℝ) : ℂ := Complex.exp (↑(-2 * π * r) * Complex.I)

lemma phase_cont : Continuous phase := by unfold phase; fun_prop

lemma phase_norm (r : ℝ) : ‖phase r‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma phase_add (r t : ℝ) : phase (r + t) = phase r * phase t := by
  unfold phase
  rw [mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]

def piece (a : Patch n) (f : E (n + 1) → ℂ) (x : E (n + 1)) : ℂ :=
  ∫ ω, phase (inner ℝ ω x) * f ω ∂patchMeasure a

lemma piece_meas (a : Patch n) {f : E (n + 1) → ℂ} (hf : Measurable f) :
    Measurable (piece a f) := by
  have hc : Continuous (fun p : E (n + 1) × E (n + 1) => phase (inner ℝ p.2 p.1)) :=
    phase_cont.comp (continuous_snd.inner continuous_fst)
  exact ((hc.measurable.mul (hf.comp measurable_snd)).stronglyMeasurable.integral_prod_right'
    (ν := patchMeasure a)).measurable

def slice (a : Patch n) (f : E (n + 1) → ℂ) (t : ℝ) (y : E n) : ℂ :=
  phase (inner ℝ (signedHeight a y) t) * (height y • f (graphPoint a y))

lemma slice_integrable (a : Patch n) {f : E (n + 1) → ℂ}
    (hf : MemLp f 2 (patchMeasure a)) (t : ℝ) : Integrable (slice a f t) volume := by
  have hi := hf.integrable one_le_two
  unfold patchMeasure at hi
  have hj := hi.comp_measurable (graph_cont a).measurable
  rw [integrable_withDensity_iff_integrable_smul' density_meas
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hj
  simp only [ENNReal.toReal_ofReal (height_nonneg _), Function.comp_apply] at hj
  exact hj.bdd_mul (c := 1)
    (phase_cont.comp ((signedHeight_cont a).inner continuous_const)).aestronglyMeasurable
    (ae_of_all _ fun _ => (phase_norm _).le)

lemma slice_energy (a : Patch n) {f : E (n + 1) → ℂ} (hf : Measurable f) (t : ℝ) :
    (∫⁻ y, ‖slice a f t y‖ₑ ^ 2) ≤ ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂patchMeasure a := by
  rw [patchMeasure, lintegral_map (hf.enorm.pow_const 2) (graph_cont a).measurable,
    lintegral_withDensity_eq_lintegral_mul _ density_meas
      (g := fun y => ‖f (graphPoint a y)‖ₑ ^ 2)
      ((hf.comp (graph_cont a).measurable).enorm.pow_const 2)]
  refine lintegral_mono fun y => ?_
  have hn : ‖slice a f t y‖ₑ = ENNReal.ofReal (height y) * ‖f (graphPoint a y)‖ₑ := by
    rw [← ofReal_norm, slice, norm_mul, phase_norm, one_mul, norm_smul,
      Real.norm_of_nonneg (height_nonneg y), ENNReal.ofReal_mul (height_nonneg y), ofReal_norm]
  rw [hn, mul_pow, Pi.mul_apply]
  have h1 : ENNReal.ofReal (height y) ≤ 1 := by
    simpa using ENNReal.ofReal_le_ofReal (height_le y)
  apply mul_le_mul_left
  rw [sq]
  exact (mul_le_mul_left h1 _).trans_eq (one_mul _)

lemma energy_lt_top {k : ℕ} {μ : Measure (E k)} {f : E k → ℂ} (hf : MemLp f 2 μ) :
    (∫⁻ y, ‖f y‖ₑ ^ 2 ∂μ) < ⊤ := by
  simpa [ENNReal.rpow_two] using
    lintegral_rpow_enorm_lt_top_of_eLpNorm_lt_top (by norm_num) (by norm_num) hf.2

lemma slice_memLp (a : Patch n) {f : E (n + 1) → ℂ} (hm : Measurable f)
    (hf : MemLp f 2 (patchMeasure a)) (t : ℝ) : MemLp (slice a f t) 2 volume := by
  refine ⟨(slice_integrable a hf t).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  simpa [ENNReal.rpow_two] using (slice_energy a hm t).trans_lt (energy_lt_top hf)

def coords (a : Patch n) (p : E n × ℝ) : E (n + 1) :=
  frame a.1 (WithLp.toLp 2 p)

lemma coords_mp (a : Patch n) : MeasurePreserving (coords a) volume volume :=
  (frame a.1).measurePreserving.comp (WithLp.volume_preserving_toLp (E n) ℝ)

lemma piece_eq (a : Patch n) {f : E (n + 1) → ℂ} (hm : Measurable f)
    (z : E n) (t : ℝ) : piece a f (coords a (z, t)) = 𝓕 (slice a f t) z := by
  have hc : Continuous (fun ω => phase (inner ℝ ω (coords a (z, t)))) :=
    phase_cont.comp (continuous_id.inner continuous_const)
  rw [piece, patchMeasure, integral_map (graph_cont a).measurable.aemeasurable
    (f := fun ω => phase (inner ℝ ω (coords a (z, t))) * f ω)
    (hc.measurable.mul hm).aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul density_meas
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), Real.fourier_eq']
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  simp only [graphPoint, coords, LinearIsometryEquiv.inner_map_map, WithLp.prod_inner_apply]
  change (ENNReal.ofReal (height y)).toReal •
    (phase (inner ℝ y z + inner ℝ (signedHeight a y) t) * f (graphPoint a y)) =
    phase (inner ℝ y z) • slice a f t y
  rw [ENNReal.toReal_ofReal (height_nonneg _), phase_add, slice, smul_eq_mul,
    Complex.real_smul, Complex.real_smul]
  ring

/- 固定法向频率 t，对切向的 n 维 Fourier 变换应用 Plancherel。 -/
lemma tangential_bound (a : Patch n) {f : E (n + 1) → ℂ} (hm : Measurable f)
    (hf : MemLp f 2 (patchMeasure a)) (t : ℝ) :
    (∫⁻ z : E n, ‖piece a f (coords a (z, t))‖ₑ ^ 2) ≤
      ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂patchMeasure a := by
  simp_rw [piece_eq a hm]
  rw [plancherel_L1_L2 (slice_integrable a hf t) (slice_memLp a hm hf t)]
  exact slice_energy a hm t

def weight (s : ℝ) (x : E n) : ℝ≥0∞ := ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-s))

def W (s : ℝ) : ℝ≥0∞ := ∫⁻ t : ℝ, ENNReal.ofReal ((1 + t ^ 2) ^ (-s))

lemma weight_meas (s : ℝ) : Measurable (weight (n := n) s) := by
  have hc : Continuous (fun x : E n => (1 + ‖x‖ ^ 2) ^ (-s)) :=
    Continuous.rpow_const (by fun_prop) (fun _ => Or.inl (by positivity))
  exact hc.measurable.ennreal_ofReal

lemma weight_le {s : ℝ} (hs : 1 / 2 < s) (a : Patch n) (z : E n) (t : ℝ) :
    weight s (coords a (z, t)) ≤ ENNReal.ofReal ((1 + t ^ 2) ^ (-s)) := by
  apply ENNReal.ofReal_le_ofReal
  apply Real.rpow_le_rpow_of_nonpos (by positivity) _ (by linarith)
  rw [coords, LinearIsometryEquiv.norm_map, WithLp.prod_norm_sq_eq_of_L2]
  change 1 + t ^ 2 ≤ 1 + (‖z‖ ^ 2 + ‖t‖ ^ 2)
  rw [Real.norm_eq_abs, sq_abs]
  linarith [sq_nonneg ‖z‖]

lemma piece_bound {s : ℝ} (hs : 1 / 2 < s) (a : Patch n) {f : E (n + 1) → ℂ}
    (hm : Measurable f) (hf : MemLp f 2 (patchMeasure a)) :
    (∫⁻ x, weight s x * ‖piece a f x‖ₑ ^ 2) ≤
      W s * ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂patchMeasure a := by
  have hfn : Measurable (fun x => weight s x * ‖piece a f x‖ₑ ^ 2) :=
    (weight_meas s).mul ((piece_meas a hm).enorm.pow_const 2)
  rw [← (coords_mp a).lintegral_comp hfn, Measure.volume_eq_prod,
    lintegral_prod_symm' (fun p => weight s (coords a p) * ‖piece a f (coords a p)‖ₑ ^ 2)
      (hfn.comp (coords_mp a).measurable)]
  unfold W
  rw [← lintegral_mul_const' _ _ (energy_lt_top hf).ne]
  refine lintegral_mono fun t => ?_
  calc
    _ ≤ ∫⁻ z : E n, ENNReal.ofReal ((1 + t ^ 2) ^ (-s)) *
          ‖piece a f (coords a (z, t))‖ₑ ^ 2 :=
      lintegral_mono fun z => mul_le_mul_left (weight_le hs a z t) _
    _ = ENNReal.ofReal ((1 + t ^ 2) ^ (-s)) *
          (∫⁻ z : E n, ‖piece a f (coords a (z, t))‖ₑ ^ 2) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ _ := mul_le_mul_right (tangential_bound a hm hf t) _

lemma patch_le (a : Patch n) : patchMeasure a ≤ surface n := by
  unfold surface
  exact Finset.single_le_sum (f := patchMeasure) (fun _ _ => bot_le) (Finset.mem_univ a)

lemma ext_sum {f : E (n + 1) → ℂ} (hf : MemLp f 2 (surface n)) (x : E (n + 1)) :
    ext f x = ∑ a : Patch n, piece a f x := by
  change (∫ ω, phase (inner ℝ ω x) * f ω ∂(∑ a : Patch n, patchMeasure a)) = _
  apply integral_finsetSum_measure
  intro a _
  have hc : Continuous (fun ω => phase (inner ℝ ω x)) :=
    phase_cont.comp (continuous_id.inner continuous_const)
  exact ((hf.mono_measure (patch_le a)).integrable one_le_two).bdd_mul (c := 1)
    hc.aestronglyMeasurable (ae_of_all _ fun _ => (phase_norm _).le)

lemma sum_sq {ι : Type} [Fintype ι] (u : ι → ℂ) :
    ‖∑ i, u i‖ₑ ^ 2 ≤ (Fintype.card ι : ℝ≥0∞) * ∑ i, ‖u i‖ₑ ^ 2 := by
  have h : ‖∑ i, u i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, ‖u i‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
    simpa using Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ))
      (fun i => ‖u i‖)
  have h' := ENNReal.ofReal_le_ofReal h
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_sum_of_nonneg
    (fun _ _ => sq_nonneg _)] at h'
  simpa only [ENNReal.ofReal_natCast, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using h'

lemma measurable_bound {s : ℝ} (hs : 1 / 2 < s) {f : E (n + 1) → ℂ}
    (hm : Measurable f) (hf : MemLp f 2 (surface n)) :
    (∫⁻ x, weight s x * ‖ext f x‖ₑ ^ 2) ≤
      (Fintype.card (Patch n) : ℝ≥0∞) * W s * ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂surface n := by
  let B (a : Patch n) (x : E (n + 1)) := weight s x * ‖piece a f x‖ₑ ^ 2
  have hB (a : Patch n) : Measurable (B a) :=
    (weight_meas s).mul ((piece_meas a hm).enorm.pow_const 2)
  let N : ℝ≥0∞ := Fintype.card (Patch n)
  calc
    _ ≤ ∫⁻ x, N * ∑ a : Patch n, B a x := by
      refine lintegral_mono fun x => ?_
      rw [ext_sum hf]
      refine (mul_le_mul_right (sum_sq (fun a : Patch n => piece a f x)) (weight s x)).trans_eq ?_
      rw [mul_left_comm]
      simp only [N, B, Finset.mul_sum]
    _ = N * ∑ a : Patch n, ∫⁻ x, B a x := by
      rw [lintegral_const_mul' N _ (ENNReal.natCast_ne_top _), lintegral_finsetSum _ (fun a _ => hB a)]
    _ ≤ N * ∑ a : Patch n, W s * ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂patchMeasure a := by
      apply mul_le_mul_right
      exact Finset.sum_le_sum fun a _ => piece_bound hs a hm (hf.mono_measure (patch_le a))
    _ = _ := by
      rw [surface, lintegral_finsetSum_measure, mul_assoc]
      simp only [N, Finset.mul_sum]

/- 任意 L² 代表元可换为可测代表元，球面积分与 Fourier 变换均不变。 -/
lemma full_bound {s : ℝ} (hs : 1 / 2 < s) {f : E (n + 1) → ℂ} (hf : MemLp f 2 (surface n)) :
    (∫⁻ x, weight s x * ‖ext f x‖ₑ ^ 2) ≤
      (Fintype.card (Patch n) : ℝ≥0∞) * W s * ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂surface n := by
  let g := hf.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[surface n] g := hf.aestronglyMeasurable.ae_eq_mk
  have hm : Measurable g := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have he : ext f = ext g := by
    funext x
    apply integral_congr_ae
    filter_upwards [hfg] with ω hω
    rw [hω]
  have hi : (∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂surface n) = ∫⁻ ω, ‖g ω‖ₑ ^ 2 ∂surface n := by
    apply lintegral_congr_ae
    filter_upwards [hfg] with ω hω
    rw [hω]
  rw [he, hi]
  exact measurable_bound hs hm (hf.ae_eq hfg)

end
end OMA.P_mo_419053_c2

open OMA.P_mo_419053_c2 MeasureTheory
open scoped ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_419053_c2.main := by
  intro n s hs
  let K : ℝ≥0∞ := (Fintype.card (Patch n) : ℝ≥0∞) * W s
  have hK : K < ⊤ := ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (weight_lintegral_lt_top hs)
  refine ⟨K.toReal + 1, by positivity, fun f hf => ?_⟩
  refine (full_bound hs hf).trans (mul_le_mul_left ?_ _)
  change K ≤ ENNReal.ofReal (K.toReal + 1)
  exact (ENNReal.ofReal_toReal hK.ne).symm.le.trans
    (ENNReal.ofReal_le_ofReal (by linarith))
