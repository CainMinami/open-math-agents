import OMAStatements.S_mo_182125_c2

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Topology unitInterval
open OMA.S_mo_182125_c2

noncomputable section
namespace SkewMoments

variable {p n : ℕ}

def phase (x : V p) : Multiplicative (V p) →* ℂ where
  toFun t := Complex.exp ((⟪x, t.toAdd⟫ : ℂ) * Complex.I)
  map_one' := by change Complex.exp ((⟪x, (0 : V p)⟫ : ℂ) * Complex.I) = 1; simp
  map_mul' t s := by
    simp only [show (t * s).toAdd = t.toAdd + s.toAdd from rfl, inner_add_right, Complex.ofReal_add, add_mul,
      Complex.exp_add]

def ev (x : V p) : Spectrum p →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (V p) (phase x)

@[simp] lemma ev_scalar (x : V p) (r : ℂ) : ev x (scalar r) = r := by
  simp [ev, scalar, phase]

@[simp] lemma ev_sine (x v : V p) : ev x (sine v) = (Real.sin ⟪x,v⟫ : ℂ) := by
  rw [sine, map_mul, map_sub, ev_scalar, Complex.ofReal_sin, Complex.sin]
  simp [ev, phase, div_eq_mul_inv, mul_assoc]

lemma ev_expansion (x : V p) (f : Spectrum p) :
    ev x f = ∑ t ∈ f.coeff.support, f.coeff t * Complex.exp ((⟪x,t⟫ : ℂ) * Complex.I) := by
  rw [ev, AddMonoidAlgebra.lift_apply]
  rfl

lemma continuous_ev (f : Spectrum p) : Continuous (fun x => ev x f) := by
  simp_rw [ev_expansion]
  fun_prop

lemma eval_integral (m : V p) {S : Matrix (Fin p) (Fin p) ℝ}
    (hS : S.PosSemidef) (f : Spectrum p) (g : V p → ℝ)
    (he : ∀ x, ev x f = (g x : ℂ)) :
    gaussianSum m S f = ∫ x, g x ∂multivariateGaussian m S := by
  have eq : (∫ x, ev x f ∂multivariateGaussian m S) =
      f.coeff.sum (fun t r => r * Complex.exp
        ((⟪t,m⟫ : ℂ) * Complex.I - ((t ⬝ᵥ S.mulVec t : ℝ) : ℂ) / 2)) := by
    simp_rw [ev_expansion]
    rw [integral_finsetSum]
    · unfold Finsupp.sum
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [integral_const_mul, ← charFun_apply, charFun_multivariateGaussian hS]
    · intro t _
      apply Integrable.const_mul
      exact Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun x =>
        (Complex.norm_exp_ofReal_mul_I _).le)
  simp_rw [he, integral_complex_ofReal] at eq
  rw [gaussianSum, ← eq, Complex.ofReal_re]

lemma phi_cont : Continuous Phi := by
  let : NullSingletonClass (gaussianReal 0 1) :=
    nullSingletonClass_gaussianReal one_ne_zero
  apply continuous_iff_continuousAt.mpr
  intro x
  have h : IntegrableOn (fun _ : ℝ => (1 : ℝ)) (Set.Iic (x + 1)) (gaussianReal 0 1) :=
    (integrable_const _).integrableOn
  have h' := h.continuousOn_Iic_primitive_Iic.continuousAt
    (Iic_mem_nhds (show x < x + 1 by linarith))
  unfold Phi
  simpa [setIntegral_const] using h'

lemma phi_pos (x : ℝ) : 0 < Phi x := by
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro h
  have hv := gaussianReal_absolutelyContinuous' 0 (v := 1) one_ne_zero h
  simp at hv

def wave (k : ℕ) (z : ℝ) : ℝ := k * Real.sin ((k : ℝ)⁻¹ * z)

lemma wave_bound (k : ℕ) (z : ℝ) : |wave k z| ≤ |z| := by
  by_cases hk : k = 0
  · simp [wave, hk]
  have hk' : 0 < (k : ℝ) := by positivity
  rw [wave, abs_mul, abs_of_pos hk']
  refine le_trans (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs hk'.le) ?_
  rw [abs_mul, abs_inv, abs_of_pos hk', ← mul_assoc, mul_inv_cancel₀ hk'.ne', one_mul]

lemma wave_lim (z : ℝ) : Tendsto (fun k => wave k z) atTop (𝓝 z) := by
  by_cases hz : z = 0
  · simp [hz, wave]
  have h : Tendsto (fun k : ℕ => (k : ℝ)⁻¹ * z) atTop (𝓝 0) := by
    simpa [div_eq_inv_mul] using tendsto_const_div_atTop_nhds_zero_nat z
  have h' := (Real.continuous_sinc.continuousAt.tendsto.comp h).mul_const z
  rw [Real.sinc_zero, one_mul] at h'
  refine h'.congr' ?_
  filter_upwards [eventually_ne_atTop 0] with k hk
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  simp only [Function.comp_apply, wave, Real.sinc_of_ne_zero (mul_ne_zero (inv_ne_zero hk') hz)]
  field_simp

def node (k : ℕ) (z : ℝ) : I :=
  ⟨(1 + Real.sin ((k : ℝ)⁻¹ * z)) * (1 / 2), by
    constructor
    · linarith [Real.neg_one_le_sin ((k : ℝ)⁻¹ * z)]
    · linarith [Real.sin_le_one ((k : ℝ)⁻¹ * z)]⟩

def approx (f : ℝ → ℝ) (k : ℕ) (z : ℝ) :=
  ∑ j : Fin (k^4 + 1), bernstein (k^4) j (node k z) *
    f (k * (2 * (bernstein.z j : ℝ) - 1))

@[simp] lemma ev_coord (x : V p) (k : ℕ) (i : Fin p) :
    ev x (coord k i) = (wave k (x i) : ℂ) := by
  simp [coord, wave, PiLp.inner_apply]

@[simp] lemma ev_factor (x v : V p) (a c : ℝ) (k : ℕ) :
    ev x (factor a c k v) =
      (approx (fun t => Phi (a + c*t)) k ⟪x,v⟫ : ℂ) := by
  simp only [factor, map_sum, map_mul, map_sub, map_one, map_pow, map_add, ev_scalar, ev_sine,
    real_inner_smul_right, approx, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bernstein_apply]
  simp only [node, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_pow,
    Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_add, Complex.ofReal_div,
    Complex.ofReal_ofNat]
  ring

lemma approx_bound {f : ℝ → ℝ} (hf : ∀ t, |f t| ≤ 1) (k : ℕ) (z : ℝ) :
    |approx f k z| ≤ 1 := by
  unfold approx
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine le_trans ?_ (bernstein.probability (k^4) (node k z)).le
  apply Finset.sum_le_sum
  intro j _
  rw [abs_mul, abs_of_nonneg bernstein_nonneg]
  exact mul_le_of_le_one_right bernstein_nonneg (hf _)

/- 缩放后的 Bernstein 节点以 wave k z 为均值，方差不超过 4/k²。 -/
lemma spread (k : ℕ) (hk : k ≠ 0) (z : ℝ) :
    (∑ j : Fin (k^4 + 1), (wave k z - k * (2 * (bernstein.z j : ℝ) - 1))^2 *
      bernstein (k^4) j (node k z)) ≤ 4 * (1 / (k : ℝ))^2 := by
  let u := node k z
  have hx : wave k z = k * (2 * (u : ℝ) - 1) := by
    simp only [u, node, wave]
    ring
  calc
    _ = 4 * (k : ℝ)^2 * ∑ j : Fin (k^4 + 1), ((u : ℝ) - (bernstein.z j : ℝ))^2 *
        bernstein (k^4) j u := by
      rw [Finset.mul_sum, hx]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (_ : ℝ) ^ 2 * bernstein (k^4) j u = _
      ring
    _ ≤ _ := by
      rw [bernstein.variance (pow_ne_zero 4 hk)]
      have h : (u : ℝ) * (1 - u) ≤ 1 := by nlinarith [sq_nonneg ((u : ℝ) - 1/2)]
      have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      push_cast
      field_simp
      nlinarith

lemma approx_lim {f : ℝ → ℝ} (hf : Continuous f) (hb : ∀ t, |f t| ≤ 1) (z : ℝ) :
    Tendsto (fun k => approx f k z) atTop (𝓝 (f z)) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨δ, hd, hc⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := z))
    (ε/2) (by positivity)
  let B : ℝ := 8 / δ^2
  have hB : 0 < B := by unfold B; positivity
  have small : Tendsto (fun k : ℕ => B * (4 * (1 / (k : ℝ))^2)) atTop (𝓝 0) := by
    simpa using (((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).pow 2).const_mul 4).const_mul B
  filter_upwards [eventually_ne_atTop 0, (Metric.tendsto_nhds.mp (wave_lim z) (δ/2)
    (by positivity)), small.eventually_lt_const (show 0 < ε/2 by positivity)] with k hk hw hs
  have step (y : ℝ) : |f y - f z| ≤ ε/2 + B * (wave k z - y)^2 := by
    by_cases hy : dist y (wave k z) < δ/2
    · have h := hc (show dist y z < δ by linarith [dist_triangle y (wave k z) z])
      rw [Real.dist_eq] at h
      exact h.le.trans (le_add_of_nonneg_right (by positivity))
    · rw [dist_comm, Real.dist_eq] at hy
      have hsq : (δ/2)^2 ≤ (wave k z - y)^2 := by
        simpa using pow_le_pow_left₀ (show 0 ≤ δ/2 by positivity) (le_of_not_gt hy) 2
      have heq : B * (δ/2)^2 = 2 := by unfold B; field_simp; ring
      linarith [abs_sub (f y) (f z), hb y, hb z, mul_le_mul_of_nonneg_left hsq hB.le]
  let u := node k z
  let t := fun j : Fin (k^4 + 1) => (k : ℝ) * (2 * (bernstein.z j : ℝ) - 1)
  rw [Real.dist_eq]
  calc
    _ = |∑ j : Fin (k^4 + 1), bernstein (k^4) j u * (f (t j) - f z)| := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, bernstein.probability, one_mul]
      rfl
    _ ≤ ∑ j : Fin (k^4 + 1), (ε/2 * bernstein (k^4) j u +
        B * ((wave k z - t j)^2 * bernstein (k^4) j u)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul, abs_of_nonneg bernstein_nonneg]
      exact (mul_le_mul_of_nonneg_left (step (t j)) bernstein_nonneg).trans_eq (by ring)
    _ < ε := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, bernstein.probability, mul_one, ← Finset.mul_sum]
      have h := mul_le_mul_of_nonneg_left (spread k hk z) hB.le
      exact (add_le_add_right h (ε/2)).trans_lt (by linarith)

def weights (b : Fin p → Fin n) (a c : ℝ) (k : ℕ) (x : V p) : ℝ :=
  ∏ i, approx (fun t => Phi (a + c*t)) k ⟪x, block b i⟫

@[simp] lemma ev_weights (b : Fin p → Fin n) (a c : ℝ) (k : ℕ) (x : V p) :
    ev x (weightSpectrum b a c k) = (weights b a c k x : ℂ) := by
  simp only [weightSpectrum, weights, map_prod, ev_factor, Complex.ofReal_prod]

lemma phi_bound (x : ℝ) : |Phi x| ≤ 1 := by
  rw [abs_of_pos (phi_pos x)]
  exact measureReal_le_one

lemma weights_bound (b : Fin p → Fin n) (a c : ℝ) (k : ℕ) (x : V p) :
    |weights b a c k x| ≤ 1 := by
  rw [weights, Finset.abs_prod]
  exact Finset.prod_le_one (fun _ _ => abs_nonneg _)
    (fun _ _ => approx_bound (fun t => phi_bound (a + c*t)) _ _)

lemma weights_lim (b : Fin p → Fin n) (a c : ℝ) (x : V p) :
    Tendsto (fun k => weights b a c k x) atTop (𝓝 (weight b a c x)) := by
  unfold weights weight
  exact tendsto_finsetProd _ fun i _ => approx_lim (phi_cont.comp (by fun_prop :
    Continuous (fun t : ℝ => a + c*t))) (fun t => phi_bound _) _

lemma weight_facts (G : Measure (V p)) [IsProbabilityMeasure G]
    (b : Fin p → Fin n) (a c : ℝ) :
    0 < (∫ x, weight b a c x ∂G) ∧
    ∀ f : V p → ℝ, Integrable f G → Integrable (fun x => f x * weight b a c x) G := by
  have hp (x : V p) : 0 < weight b a c x := Finset.prod_pos fun _ _ => phi_pos _
  have hc : Continuous (weight b a c) := by
    unfold weight
    exact continuous_finsetProd _ fun _ _ => phi_cont.comp (by fun_prop)
  have hb : ∀ᵐ x ∂G, ‖weight b a c x‖ ≤ 1 := by
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_pos (hp x)]
    exact Finset.prod_le_one (fun _ _ => (phi_pos _).le) (fun _ _ => measureReal_le_one)
  refine ⟨?_, fun _ hf => hf.mul_bdd hc.aestronglyMeasurable hb⟩
  have hi := Integrable.of_bound hc.aestronglyMeasurable 1 hb
  rw [integral_pos_iff_support_of_nonneg (fun x => (hp x).le) hi,
    show Function.support (weight b a c) = Set.univ from
      Set.eq_univ_of_forall (fun x => (hp x).ne'), measure_univ]
  exact zero_lt_one

lemma sum_lim (m : V p) {S : Matrix (Fin p) (Fin p) ℝ} (hS : S.PosSemidef)
    (F : ℕ → Spectrum p) (g : ℕ → V p → ℝ) (f D : V p → ℝ)
    (hev : ∀ k x, ev x (F k) = (g k x : ℂ))
    (hi : Integrable D (multivariateGaussian m S))
    (hb : ∀ k x, |g k x| ≤ D x)
    (hl : ∀ x, Tendsto (fun k => g k x) atTop (𝓝 (f x))) :
    Tendsto (fun k => gaussianSum m S (F k)) atTop
      (𝓝 (∫ x, f x ∂multivariateGaussian m S)) := by
  have hc (k : ℕ) : Continuous (g k) := by
    have h := Complex.continuous_re.comp (continuous_ev (F k))
    simpa only [Function.comp_def, hev, Complex.ofReal_re] using h
  simp_rw [fun k => eval_integral m hS (F k) (g k) (hev k)]
  exact tendsto_integral_of_dominated_convergence D
    (fun k => (hc k).aestronglyMeasurable) hi
    (fun k => ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb k x)
    (ae_of_all _ hl)

end SkewMoments

open SkewMoments

theorem OMA.solution : type_of% @OMA.S_mo_182125_c2.main := by
  intro p n _ _ b _ S hS a c m
  let G := multivariateGaussian m S
  let W := weightSpectrum b a c
  let w := weight b a c
  let Z := ∫ x, w x ∂G
  let F := gaussianSum m S
  let M := fun k i => F (coord k i * W k) / F (W k)
  let μ := fun i : Fin p => (∫ x, x i * w x ∂G) / Z
  have hs := hS.posSemidef
  obtain ⟨hp, hint⟩ := weight_facts G b a c
  have hZ : Tendsto (fun k => F (W k)) atTop (𝓝 Z) :=
    sum_lim m hs W (weights b a c) w (fun _ => 1)
      (ev_weights b a c) (integrable_const _) (weights_bound b a c) (weights_lim b a c)
  have hL (i : Fin p) : MemLp (fun x : V p => x i) 2 G :=
    IsGaussian.memLp_two_id.comp_measurePreserving
      (measurePreserving_eval_multivariateGaussian hs)
  have hm (i : Fin p) : Tendsto (fun k => M k i) atTop (𝓝 (μ i)) := by
    refine Tendsto.div ?_ hZ hp.ne'
    refine sum_lim m hs (fun k => coord k i * W k)
      (fun k x => wave k (x i) * weights b a c k x) (fun x => x i * w x)
      (fun x => |x i|) ?_ ((hL i).integrable (by norm_num)).abs ?_ ?_
    · intro k x
      simp only [W, map_mul, ev_coord, ev_weights, Complex.ofReal_mul]
    · intro k x
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (weights_bound b a c k x)).trans
        (wave_bound k _)
    · intro x
      exact (wave_lim _).mul (weights_lim b a c x)
  refine ⟨hp, hZ, fun i => hint _ ((hL i).integrable (by norm_num)),
    fun i j => hint _ ((hL i).integrable_mul (hL j)), hm, ?_⟩
  intro i j
  refine Tendsto.sub (Tendsto.div ?_ hZ hp.ne') ((hm i).mul (hm j))
  refine sum_lim m hs (fun k => coord k i * coord k j * W k)
    (fun k x => wave k (x i) * wave k (x j) * weights b a c k x)
    (fun x => x i * x j * w x) (fun x => |x i * x j|) ?_
    ((hL i).integrable_mul (hL j)).abs ?_ ?_
  · intro k x
    simp only [W, map_mul, ev_coord, ev_weights, Complex.ofReal_mul]
  · intro k x
    rw [abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) (weights_bound b a c k x)).trans ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul (wave_bound k _) (wave_bound k _) (abs_nonneg _) (abs_nonneg _)
  · intro x
    exact ((wave_lim _).mul (wave_lim _)).mul (weights_lim b a c x)

end
