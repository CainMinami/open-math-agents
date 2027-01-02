import OMAStatements.S_arxiv_2609_21794_c2
import Mathlib

/-!
Proof of arxiv-2609.21794-c2. The result is Theorem 1.2 of A. Henrot, I. Mazari-Fouquer, Y. Privat and
D. Stantejsky, arXiv:2609.21794, https://arxiv.org/abs/2609.21794 . The argument below is a different, elementary one.

Let `Ψ` be a test field in `Ω` and let `E ∈ H₀(curl)` be divergence free. Stretch `ℝ³` by the factor `s ≥ 1` about a
point `a`, or about a line: `A_s`. Cartan's formula gives that the derivative in `s` of the pulled back field
`A_s^* Ψ` is the gradient of a test function of `Ω` (by convexity, since `A_s⁻¹` contracts `Ω` into itself) plus a term
which only contains `curl Ψ`. The gradient is orthogonal to `E`. Integrating in `s` bounds `∫ E · Ψ` by
`2 diam(Ω) |E| |curl Ψ|` for the stretching about a point (lemma `hom_cone`), and by
`width(Ω) log S |E| |curl Ψ|` plus an end term, the mass of `E` in a thin tube around the line, for the stretching about
a line (`hom_line`).

Let `p q` realise the diameter `ℓ` of `Ω` and let `w` be the largest distance of a point of `Ω` to the line `p q`. If
`ℓ / w` is bounded, the first estimate suffices. Otherwise cut `Ψ` with two logarithmic cut-off functions of the
coordinate along `p q`: the two end parts are treated with the stretching about `p` and `q`, the middle part with the
stretching about two parallel lines whose tubes are disjoint, so that one of them carries at most half of the mass of
`E`. All errors are absorbed, and `∫ |E|² ≤ K ℓ w ∫ |curl E|²` (`key_ineq`). Finally `Per(Ω) ≥ ℓ w / 64`, tested with a
field orthogonal to the plane of a triangle contained in the closure of `Ω` (`per_lower`).
-/

open OMA.S_arxiv_2609_21794_c2 MeasureTheory Filter Topology Set
open scoped ENNReal

namespace MX

theorem inner3 (x y : E3) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply, conj_trivial]; ring

theorem nsq3 (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three]

theorem fd_expand (F : E3 → E3) (x y : E3) (j : Fin 3) :
    fderiv ℝ F x y j = y 0 * pd F 0 j x + y 1 * pd F 1 j x + y 2 * pd F 2 j x := by
  have hy : y = y 0 • EuclideanSpace.single 0 1 + y 1 • EuclideanSpace.single 1 1
      + y 2 • EuclideanSpace.single 2 (1 : ℝ) := by
    ext i; fin_cases i <;> simp
  conv_lhs => rw [hy]
  simp [pd, map_add, map_smul]

theorem curl_pair (F : E3 → E3) (x X W : E3) :
    |inner ℝ (fderiv ℝ F x X) W - inner ℝ (fderiv ℝ F x W) X| ≤ ‖curl F x‖ * ‖X‖ * ‖W‖ := by
  apply abs_le_of_sq_le_sq _ (by positivity)
  have c0 : curl F x 0 = pd F 1 2 x - pd F 2 1 x := by simp [curl]
  have c1 : curl F x 1 = pd F 2 0 x - pd F 0 2 x := by simp [curl]
  have c2 : curl F x 2 = pd F 0 1 x - pd F 1 0 x := by simp [curl]
  rw [mul_pow, mul_pow, nsq3, nsq3, nsq3, inner3, inner3, c0, c1, c2]
  simp only [fd_expand]
  generalize pd F 0 0 x = a00
  generalize pd F 1 1 x = a11
  generalize pd F 2 2 x = a22
  generalize pd F 0 1 x = a01
  generalize pd F 1 0 x = a10
  generalize pd F 0 2 x = a02
  generalize pd F 2 0 x = a20
  generalize pd F 1 2 x = a12
  generalize pd F 2 1 x = a21
  generalize X 0 = X0
  generalize X 1 = X1
  generalize X 2 = X2
  generalize W 0 = W0
  generalize W 1 = W1
  generalize W 2 = W2
  rw [← sub_nonneg]
  have : ((a12 - a21) ^ 2 + (a20 - a02) ^ 2 + (a01 - a10) ^ 2) * (X0 ^ 2 + X1 ^ 2 + X2 ^ 2) *
      (W0 ^ 2 + W1 ^ 2 + W2 ^ 2) -
      ((X0 * a00 + X1 * a10 + X2 * a20) * W0 + (X0 * a01 + X1 * a11 + X2 * a21) * W1 +
          (X0 * a02 + X1 * a12 + X2 * a22) * W2 -
        ((W0 * a00 + W1 * a10 + W2 * a20) * X0 + (W0 * a01 + W1 * a11 + W2 * a21) * X1 +
          (W0 * a02 + W1 * a12 + W2 * a22) * X2)) ^ 2
      = ((a12 - a21) ^ 2 + (a20 - a02) ^ 2 + (a01 - a10) ^ 2) * (X0 * W0 + X1 * W1 + X2 * W2) ^ 2
      + ((a12 - a21) * (X2 * W0 - X0 * W2) - (a20 - a02) * (X1 * W2 - X2 * W1)) ^ 2
      + ((a20 - a02) * (X0 * W1 - X1 * W0) - (a01 - a10) * (X2 * W0 - X0 * W2)) ^ 2
      + ((a01 - a10) * (X1 * W2 - X2 * W1) - (a12 - a21) * (X0 * W1 - X1 * W0)) ^ 2 := by ring
  rw [this]
  positivity

/-- Projection to the orthogonal complement of `v` (`v = 0` or `|v| = 1`). -/
noncomputable def Pm (v y : E3) : E3 := y - (inner ℝ v y) • v

/-- The stretching by the factor `s` orthogonally to `v`. -/
noncomputable def Mm (v : E3) (s : ℝ) (y : E3) : E3 := s • y + ((1 - s) * inner ℝ v y) • v

/-- The stretching about the base point `a`. -/
noncomputable def Am (a v : E3) (s : ℝ) (u : E3) : E3 := a + Mm v s (u - a)

noncomputable def PmL (v : E3) : E3 →L[ℝ] E3 :=
  ContinuousLinearMap.id ℝ E3 - (innerSL ℝ v).smulRight v

noncomputable def MmL (v : E3) (s : ℝ) : E3 →L[ℝ] E3 :=
  s • ContinuousLinearMap.id ℝ E3 + ((1 - s) • innerSL ℝ v).smulRight v

theorem PmL_apply (v y : E3) : PmL v y = Pm v y := by simp [PmL, Pm]
theorem MmL_apply (v : E3) (s : ℝ) (y : E3) : MmL v s y = Mm v s y := by simp [MmL, Mm]

def Good (v : E3) : Prop := v = 0 ∨ ‖v‖ = 1

theorem Good.inner_mul {v : E3} (hv : Good v) (y : E3) :
    (inner ℝ v y : ℝ) * inner ℝ v v = inner ℝ v y := by
  rcases hv with rfl | h
  · simp
  · rw [real_inner_self_eq_norm_sq, h]; ring

theorem inner_Mm {v : E3} (hv : Good v) (s : ℝ) (y : E3) :
    (inner ℝ v (Mm v s y) : ℝ) = inner ℝ v y := by
  rw [Mm, inner_add_right, inner_smul_right, inner_smul_right, mul_assoc, hv.inner_mul]; ring

theorem Pm_Mm {v : E3} (hv : Good v) (s : ℝ) (y : E3) : Pm v (Mm v s y) = s • Pm v y := by
  rw [Pm, inner_Mm hv, Mm, Pm]; module

theorem norm_Mm_le {v : E3} (hv : Good v) {s : ℝ} (hs : 1 ≤ s) (y : E3) :
    ‖Mm v s y‖ ≤ s * ‖y‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  have h1 : ‖Mm v s y‖ ^ 2 = s ^ 2 * ‖y‖ ^ 2 + (1 - s) * (1 + s) * (inner ℝ v y) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have h := hv.inner_mul y
    conv_lhs => rw [Mm]
    simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial]
    rw [real_inner_comm v y]
    linear_combination ((1 - s) * (1 - s) * inner ℝ v y) * h
  rw [h1, mul_pow]
  nlinarith [sq_nonneg (inner ℝ v y : ℝ), mul_nonneg (mul_nonneg (sub_nonneg.2 hs) (by linarith : (0:ℝ) ≤ 1 + s)) (sq_nonneg (inner ℝ v y : ℝ))]

theorem Mm_symm (v : E3) (s : ℝ) (x y : E3) :
    (inner ℝ x (Mm v s y) : ℝ) = inner ℝ y (Mm v s x) := by
  simp only [Mm, inner_add_right, inner_smul_right]
  rw [real_inner_comm x y, real_inner_comm v y, real_inner_comm v x]; ring

theorem Pm_symm (v : E3) (x y : E3) :
    (inner ℝ x (Pm v y) : ℝ) = inner ℝ y (Pm v x) := by
  simp only [Pm, inner_sub_right, inner_smul_right]
  rw [real_inner_comm x y, real_inner_comm v y, real_inner_comm v x]; ring

theorem det_MmL (v : E3) (s : ℝ) :
    LinearMap.det (MmL v s : E3 →ₗ[ℝ] E3) = s ^ 2 * (s + (1 - s) * ‖v‖ ^ 2) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, nsq3]
  simp [MmL_apply, Mm, inner3]
  ring

theorem cv {v : E3} (a : E3) {s : ℝ} (hd : 0 < s ^ 2 * (s + (1 - s) * ‖v‖ ^ 2)) {f : E3 → ℝ}
    (hf : Continuous f) (hfi : Integrable f) :
    Integrable (fun u => f (Am a v s u)) ∧
      ∫ u, f (Am a v s u) = (s ^ 2 * (s + (1 - s) * ‖v‖ ^ 2))⁻¹ * ∫ z, f z := by
  set D := s ^ 2 * (s + (1 - s) * ‖v‖ ^ 2) with hD
  set L : E3 →ₗ[ℝ] E3 := (MmL v s : E3 →ₗ[ℝ] E3) with hL
  have hdet : LinearMap.det L = D := det_MmL v s
  have hmap := Measure.map_linearMap_addHaar_eq_smul_addHaar (volume : Measure E3)
    (f := L) (by rw [hdet]; exact hd.ne')
  rw [hdet, abs_of_pos (inv_pos.2 hd)] at hmap
  set g : E3 → ℝ := fun y => f (y + (a - Mm v s a)) with hg
  have hgc : Continuous g := by fun_prop
  have hgi : Integrable g := hfi.comp_add_right _
  have hLc : Continuous L := (MmL v s).continuous
  have e : (fun u => f (Am a v s u)) = fun u => g (L u) := by
    funext u
    have : L u = Mm v s u := MmL_apply v s u
    simp only [hg, this]
    congr 1
    simp only [Am, Mm, inner_sub_right]
    module
  have hgm : AEStronglyMeasurable g (Measure.map L volume) := hgc.aestronglyMeasurable
  rw [e]
  constructor
  · have : Integrable g (Measure.map L volume) := by
      rw [hmap]; exact hgi.smul_measure ENNReal.ofReal_ne_top
    exact (integrable_map_measure hgm hLc.aemeasurable).1 this
  · rw [← integral_map hLc.aemeasurable hgm, hmap, integral_smul_measure,
      ENNReal.toReal_ofReal (inv_pos.2 hd).le, smul_eq_mul, hg, integral_add_right_eq_self]

theorem nrm_toLp {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {μ : Measure E3}
    {f : E3 → F} (hf : MemLp f 2 μ) : ‖hf.toLp f‖ = √(∫ x, ‖f x‖ ^ 2 ∂μ) := by
  rw [← Real.sqrt_sq (norm_nonneg (hf.toLp f)), ← real_inner_self_eq_norm_sq, L2.inner_def]
  congr 1
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx, real_inner_self_eq_norm_sq]

theorem cs {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {μ : Measure E3}
    {f g : E3 → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    |∫ x, inner ℝ (f x) (g x) ∂μ| ≤ √(∫ x, ‖f x‖ ^ 2 ∂μ) * √(∫ x, ‖g x‖ ^ 2 ∂μ) := by
  rw [← nrm_toLp hf, ← nrm_toLp hg]
  have h := abs_real_inner_le_norm (hf.toLp f) (hg.toLp g)
  rw [L2.inner_def] at h
  convert h using 2
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
  rw [hx, hy]

theorem tri {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {μ : Measure E3}
    {f g : E3 → F} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    √(∫ x, ‖g x‖ ^ 2 ∂μ) ≤ √(∫ x, ‖f x‖ ^ 2 ∂μ) + √(∫ x, ‖g x - f x‖ ^ 2 ∂μ) := by
  have h := nrm_toLp (hg.sub hf)
  simp only [Pi.sub_apply] at h
  rw [← nrm_toLp hf, ← nrm_toLp hg, ← h, MemLp.toLp_sub]
  have := norm_add_le (hf.toLp f) (hg.toLp g - hf.toLp f)
  simpa using this

theorem contDiff_curl {Ψ : E3 → E3} (h : ContDiff ℝ (⊤ : ℕ∞) Ψ) : Continuous (curl Ψ) := by
  have h1 : Continuous (fderiv ℝ Ψ) := h.continuous_fderiv (by simp)
  have h2 : ∀ i j, Continuous (pd Ψ i j) := by
    intro i j
    have : Continuous (fun x => fderiv ℝ Ψ x (EuclideanSpace.single i 1)) := by fun_prop
    exact (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).continuous.comp this
  unfold curl
  apply (PiLp.continuous_toLp 2 _).comp
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp <;> [exact (h2 1 2).sub (h2 2 1); exact (h2 2 0).sub (h2 0 2); exact (h2 0 1).sub (h2 1 0)]

theorem curl_zero {Ψ : E3 → E3} {z : E3} (hz : z ∉ tsupport Ψ) : curl Ψ z = 0 := by
  have : fderiv ℝ Ψ z = 0 := by
    by_contra h
    exact hz (support_fderiv_subset ℝ h)
  unfold curl pd
  rw [this]
  ext i; fin_cases i <;> simp

theorem hasDerivAt_Mm (v : E3) {y : ℝ → E3} {y' : E3} {s : ℝ} (hy : HasDerivAt y y' s) :
    HasDerivAt (fun t => Mm v t (y t)) (Pm v (y s) + Mm v s y') s := by
  have h1 := (hasDerivAt_id s).smul hy
  have hi : HasDerivAt (fun t => (inner ℝ v (y t) : ℝ)) (inner ℝ v y') s :=
    (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt s hy
  have h2 := (((hasDerivAt_id s).const_sub 1).mul hi).smul_const v
  refine HasDerivAt.congr_deriv (h1.add h2) ?_
  simp only [Pm, Mm, id]
  module

theorem hasDerivAt_Am (a v u : E3) (s : ℝ) :
    HasDerivAt (fun t => Am a v t u) (Pm v (u - a)) s := by
  have h := (hasDerivAt_Mm v (hasDerivAt_const s (u - a))).const_add a
  refine HasDerivAt.congr_deriv h ?_
  simp [Mm]

theorem cont_Mm {X : Type*} [TopologicalSpace X] (v : E3) {s : X → ℝ} {y : X → E3} (hs : Continuous s)
    (hy : Continuous y) : Continuous (fun x => Mm v (s x) (y x)) := by
  unfold Mm; fun_prop

theorem cont_Pm {X : Type*} [TopologicalSpace X] (v : E3) {y : X → E3}
    (hy : Continuous y) : Continuous (fun x => Pm v (y x)) := by
  unfold Pm; fun_prop

theorem cont_Am {X : Type*} [TopologicalSpace X] (a v : E3) {s : X → ℝ} {y : X → E3} (hs : Continuous s)
    (hy : Continuous y) : Continuous (fun x => Am a v (s x) (y x)) := by
  unfold Am; exact continuous_const.add (cont_Mm v hs (hy.sub continuous_const))

theorem intE {Ω : Set E3} (hb : Bornology.IsBounded Ω) {E : E3 → E3}
    (hE : MemLp E 2 (volume.restrict Ω)) : Integrable E (volume.restrict Ω) := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simpa using hb.measure_lt_top⟩
  exact hE.integrable (by norm_num)

theorem int_inner {Ω : Set E3} (hΩ : MeasurableSet Ω) (hb : Bornology.IsBounded Ω) {E : E3 → E3}
    (hE : MemLp E 2 (volume.restrict Ω)) {g : E3 → E3} (hg : Continuous g) :
    Integrable (fun u => (inner ℝ (E u) (g u) : ℝ)) (volume.restrict Ω) := by
  obtain ⟨K, hK⟩ := hb.isCompact_closure.exists_bound_of_continuousOn hg.continuousOn
  refine ((intE hb hE).norm.mul_const K).mono' (hE.1.inner hg.aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem hΩ] with u hu
  exact (norm_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left (hK u (subset_closure hu)) (norm_nonneg _))

theorem hom_deriv {Ω : Set E3} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {E : E3 → E3}
    (hE : MemLp E 2 (volume.restrict Ω)) (hdiv : IsDivFree Ω E) {a v : E3} (hv : Good v)
    {Ψ : E3 → E3} (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ) (hcs : HasCompactSupport Ψ) {s : ℝ} (hs : 1 ≤ s)
    (hd : 0 < s ^ 2 * (s + (1 - s) * ‖v‖ ^ 2))
    (hsupp : ∀ u, Am a v s u ∈ tsupport Ψ → u ∈ Ω) :
    ∃ d, HasDerivAt (fun t => ∫ u in Ω, (inner ℝ (E u) (Mm v t (Ψ (Am a v t u))) : ℝ)) d s ∧
      |d| ≤ √(∫ u in Ω, ‖E u‖ ^ 2) * √((s ^ 2 * (s + (1 - s) * ‖v‖ ^ 2))⁻¹ *
        ∫ z, (‖Pm v (z - a)‖ * ‖curl Ψ z‖) ^ 2) := by
  have hΨc : Continuous Ψ := hΨ.continuous
  have hdΨ : Continuous (fderiv ℝ Ψ) := hΨ.continuous_fderiv (by simp)
  have hΨd : Differentiable ℝ Ψ := hΨ.differentiable (by simp)
  set W : ℝ × E3 → E3 := fun p => Pm v (Ψ (Am a v p.1 p.2)) +
    Mm v p.1 (fderiv ℝ Ψ (Am a v p.1 p.2) (Pm v (p.2 - a))) with hW
  have hAc : Continuous (fun p : ℝ × E3 => Am a v p.1 p.2) := cont_Am a v continuous_fst continuous_snd
  have hWc : Continuous W := by
    refine (cont_Pm v (hΨc.comp hAc)).add (cont_Mm v continuous_fst ?_)
    exact (hdΨ.comp hAc).clm_apply (cont_Pm v (continuous_snd.sub continuous_const))
  obtain ⟨K, hK⟩ := ((isCompact_closedBall s 1).prod hb.isCompact_closure).exists_bound_of_continuousOn
    hWc.continuousOn
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict Ω)
    (F := fun t u => (inner ℝ (E u) (Mm v t (Ψ (Am a v t u))) : ℝ))
    (F' := fun t u => (inner ℝ (E u) (W (t, u)) : ℝ)) (bound := fun u => ‖E u‖ * K)
    (x₀ := s) (s := Metric.closedBall s 1) (Metric.closedBall_mem_nhds s one_pos)
    (Eventually.of_forall fun t => hE.1.inner
      (cont_Mm v continuous_const (hΨc.comp (cont_Am a v continuous_const continuous_id))).aestronglyMeasurable)
    (int_inner hΩ.measurableSet hb hE
      (cont_Mm v continuous_const (hΨc.comp (cont_Am a v continuous_const continuous_id))))
    (hE.1.inner (hWc.comp (by fun_prop : Continuous fun u : E3 => (s, u))).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem hΩ.measurableSet] with u hu t ht
      exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (hK (t, u) ⟨ht, subset_closure hu⟩) (norm_nonneg _)))
    ((intE hb hE).norm.mul_const K)
    (by
      refine Eventually.of_forall fun u t _ => ?_
      have h2 : HasDerivAt (fun t => Ψ (Am a v t u)) (fderiv ℝ Ψ (Am a v t u) (Pm v (u - a))) t :=
        (hΨd _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_Am a v u t)
      have h3 := (innerSL ℝ (E u)).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_Mm v h2)
      exact h3)
  refine ⟨_, hder.2, ?_⟩
  -- the exact part
  set φ : E3 → ℝ := fun u => inner ℝ (Ψ (Am a v s u)) (Pm v (u - a)) with hφ
  have hAeq : (fun u => Am a v s u) = fun u => a + MmL v s (u - a) := by
    funext u; rw [MmL_apply]; rfl
  have hPeq : (fun u => Pm v (u - a)) = fun u => PmL v (u - a) := by
    funext u; rw [PmL_apply]
  have hAsm : ContDiff ℝ (⊤ : ℕ∞) (fun u => Am a v s u) := by rw [hAeq]; fun_prop
  have hPsm : ContDiff ℝ (⊤ : ℕ∞) (fun u => Pm v (u - a)) := by rw [hPeq]; fun_prop
  have hKcl : IsClosed {u | Am a v s u ∈ tsupport Ψ} :=
    (isClosed_tsupport Ψ).preimage hAsm.continuous
  have hsub : tsupport φ ⊆ {u | Am a v s u ∈ tsupport Ψ} := by
    apply closure_minimal _ hKcl
    intro u hu
    by_contra h
    apply hu
    simp only [hφ]
    rw [image_eq_zero_of_notMem_tsupport h, inner_zero_left]
  have htest : IsTest Ω φ := by
    refine ⟨(hΨ.comp hAsm).inner ℝ hPsm, ?_, hsub.trans hsupp⟩
    exact (Metric.isCompact_of_isClosed_isBounded hKcl (hb.subset hsupp)).of_isClosed_subset
      (isClosed_tsupport φ) hsub
  have hφ' : ∀ u e, fderiv ℝ φ u e = inner ℝ (fderiv ℝ Ψ (Am a v s u) (Mm v s e)) (Pm v (u - a)) +
      inner ℝ (Ψ (Am a v s u)) (Pm v e) := by
    intro u e
    have h1 : HasFDerivAt (fun u => Am a v s u) (MmL v s) u := by
      rw [hAeq]
      exact ((MmL v s).hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const a)).const_add a
    have h2 : HasFDerivAt (fun u => Pm v (u - a)) (PmL v) u := by
      rw [hPeq]
      exact (PmL v).hasFDerivAt.comp u ((hasFDerivAt_id u).sub_const a)
    have h3 := ((hΨd (Am a v s u)).hasFDerivAt.comp u h1).inner ℝ h2
    have h4 : fderiv ℝ φ u = _ := h3.fderiv
    rw [h4]
    simp [fderivInnerCLM_apply, MmL_apply, PmL_apply, add_comm]
  have h0 := hdiv φ htest
  have hcontφ : Continuous (fun u => (fderiv ℝ φ u : E3 →L[ℝ] ℝ)) :=
    htest.1.continuous_fderiv (by simp)
  have hintφ : Integrable (fun u => fderiv ℝ φ u (E u)) (volume.restrict Ω) := by
    have hg : Continuous (fun u => (InnerProductSpace.toDual ℝ E3).symm (fderiv ℝ φ u)) :=
      (InnerProductSpace.toDual ℝ E3).symm.continuous.comp hcontφ
    refine (int_inner hΩ.measurableSet hb hE hg).congr (Eventually.of_forall fun u => ?_)
    simp only
    rw [real_inner_comm, InnerProductSpace.toDual_symm_apply]
  have hdiff : ∫ u in Ω, (inner ℝ (E u) (W (s, u)) : ℝ) =
      ∫ u in Ω, ((inner ℝ (E u) (W (s, u)) : ℝ) - fderiv ℝ φ u (E u)) := by
    rw [integral_sub hder.1 hintφ, h0, sub_zero]
  rw [hdiff]
  set r : E3 → ℝ := fun z => ‖Pm v (z - a)‖ * ‖curl Ψ z‖ with hr
  have hrc : Continuous r :=
    (cont_Pm v (continuous_id.sub continuous_const)).norm.mul (contDiff_curl hΨ).norm
  have hrcs : HasCompactSupport (fun z => r z ^ 2) := by
    apply hcs.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport Ψ)
    intro z hz
    by_contra h
    apply hz
    simp [hr, curl_zero h]
  obtain ⟨hci, hcv⟩ := cv (f := fun z => r z ^ 2) a hd (hrc.pow 2)
    ((hrc.pow 2).integrable_of_hasCompactSupport hrcs)
  have hrA : Continuous (fun u => r (Am a v s u)) := hrc.comp hAsm.continuous
  have hptw : ∀ u, |(inner ℝ (E u) (W (s, u)) : ℝ) - fderiv ℝ φ u (E u)| ≤ ‖E u‖ * r (Am a v s u) := by
    intro u
    have hz : Am a v s u - a = Mm v s (u - a) := by simp [Am]
    have e1 : (inner ℝ (E u) (W (s, u)) : ℝ) - fderiv ℝ φ u (E u) =
        inner ℝ (fderiv ℝ Ψ (Am a v s u) (Pm v (u - a))) (Mm v s (E u)) -
        inner ℝ (fderiv ℝ Ψ (Am a v s u) (Mm v s (E u))) (Pm v (u - a)) := by
      rw [hφ', hW]
      simp only [inner_add_right]
      rw [Pm_symm v (E u), Mm_symm v s (E u)]; ring
    rw [e1]
    refine (curl_pair Ψ _ _ _).trans ?_
    have h4 : ‖Pm v (Am a v s u - a)‖ = s * ‖Pm v (u - a)‖ := by
      rw [hz, Pm_Mm hv, norm_smul, Real.norm_of_nonneg (by linarith)]
    simp only [hr]
    rw [h4]
    have h5 := norm_Mm_le hv hs (E u)
    have h6 : 0 ≤ ‖curl Ψ (Am a v s u)‖ * ‖Pm v (u - a)‖ := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h5 h6]
  have hrL : MemLp (fun u => r (Am a v s u)) 2 (volume.restrict Ω) := by
    rw [memLp_two_iff_integrable_sq hrA.aestronglyMeasurable]
    exact hci.restrict
  have hcs' := cs (F := ℝ) hE.norm hrL
  have hle : |∫ u in Ω, ((inner ℝ (E u) (W (s, u)) : ℝ) - fderiv ℝ φ u (E u))| ≤
      ∫ u in Ω, (inner ℝ (‖E u‖) (r (Am a v s u)) : ℝ) := by
    have := norm_integral_le_of_norm_le (μ := volume.restrict Ω)
      (f := fun u => (inner ℝ (E u) (W (s, u)) : ℝ) - fderiv ℝ φ u (E u))
      (g := fun u => (inner ℝ (‖E u‖) (r (Am a v s u)) : ℝ)) ?_ (Eventually.of_forall fun u => ?_)
    · simpa using this
    · have := (hE.norm.integrable_mul hrL)
      refine this.congr (Eventually.of_forall fun u => ?_)
      simp [mul_comm]
    · refine (hptw u).trans (le_of_eq ?_)
      simp [mul_comm]
  refine (hle.trans (le_abs_self _)).trans (hcs'.trans ?_)
  simp only [norm_norm]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  rw [← hcv]
  simp only [Real.norm_eq_abs, sq_abs]
  exact setIntegral_le_integral hci (Eventually.of_forall fun u => sq_nonneg _)

theorem end_term {Ω : Set E3} (hΩ : IsOpen Ω) {E : E3 → E3}
    (hE : MemLp E 2 (volume.restrict Ω)) {a v : E3} (hv : Good v)
    {Ψ : E3 → E3} (hΨ : Continuous Ψ) (hcs : HasCompactSupport Ψ) {s : ℝ} (hs : 1 ≤ s)
    (hd : 0 < s ^ 2 * (s + (1 - s) * ‖v‖ ^ 2)) :
    |∫ u in Ω, (inner ℝ (E u) (Mm v s (Ψ (Am a v s u))) : ℝ)| ≤
      √(∫ u in Ω ∩ {u | Am a v s u ∈ tsupport Ψ}, ‖E u‖ ^ 2) *
      √(s ^ 2 * ((s ^ 2 * (s + (1 - s) * ‖v‖ ^ 2))⁻¹ * ∫ z, ‖Ψ z‖ ^ 2)) := by
  have hAc : Continuous (fun u => Am a v s u) := cont_Am a v continuous_const continuous_id
  have hT : MeasurableSet {u | Am a v s u ∈ tsupport Ψ} :=
    ((isClosed_tsupport Ψ).preimage hAc).measurableSet
  have e : ∫ u in Ω, (inner ℝ (E u) (Mm v s (Ψ (Am a v s u))) : ℝ) =
      ∫ u in Ω ∩ {u | Am a v s u ∈ tsupport Ψ}, (inner ℝ (E u) (Mm v s (Ψ (Am a v s u))) : ℝ) := by
    apply setIntegral_eq_of_subset_of_forall_diff_eq_zero hΩ.measurableSet inter_subset_left
    intro u hu
    have : Am a v s u ∉ tsupport Ψ := fun h => hu.2 ⟨hu.1, h⟩
    rw [image_eq_zero_of_notMem_tsupport this]
    simp [Mm]
  rw [e]
  have hcs2 : HasCompactSupport (fun z => ‖Ψ z‖ ^ 2) := by
    apply hcs.of_isClosed_subset (isClosed_tsupport _)
    apply closure_minimal _ (isClosed_tsupport Ψ)
    intro z hz
    by_contra h
    apply hz
    simp [image_eq_zero_of_notMem_tsupport h]
  obtain ⟨hci, hcv⟩ := cv (f := fun z => ‖Ψ z‖ ^ 2) a hd (hΨ.norm.pow 2)
    ((hΨ.norm.pow 2).integrable_of_hasCompactSupport hcs2)
  have hgc : Continuous (fun u => Mm v s (Ψ (Am a v s u))) := cont_Mm v continuous_const (hΨ.comp hAc)
  have hb : ∀ u, ‖Mm v s (Ψ (Am a v s u))‖ ^ 2 ≤ s ^ 2 * ‖Ψ (Am a v s u)‖ ^ 2 := by
    intro u
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_Mm_le hv hs _) 2
  have hgi : Integrable (fun u => ‖Mm v s (Ψ (Am a v s u))‖ ^ 2) := by
    refine (hci.const_mul (s ^ 2)).mono' (hgc.norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (by positivity)]
    exact hb u
  have hgL : MemLp (fun u => Mm v s (Ψ (Am a v s u))) 2
      (volume.restrict (Ω ∩ {u | Am a v s u ∈ tsupport Ψ})) := by
    rw [memLp_two_iff_integrable_sq_norm hgc.aestronglyMeasurable]
    exact hgi.restrict
  refine (cs (hE.mono_measure (Measure.restrict_mono inter_subset_left le_rfl)) hgL).trans ?_
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  rw [← hcv, ← integral_const_mul]
  refine (setIntegral_le_integral hgi (Eventually.of_forall fun u => sq_nonneg _)).trans ?_
  exact integral_mono hgi (hci.const_mul _) hb

theorem Am_one (a v u : E3) : Am a v 1 u = u := by simp [Am, Mm]

theorem hom_cone {Ω : Set E3} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {E : E3 → E3}
    (hE : MemLp E 2 (volume.restrict Ω)) (hdiv : IsDivFree Ω E) {a : E3}
    {Ψ : E3 → E3} (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ) (hcs : HasCompactSupport Ψ)
    (hsupp : ∀ s, 1 ≤ s → ∀ u, Am a 0 s u ∈ tsupport Ψ → u ∈ Ω) {N : ℝ} (hN0 : 0 ≤ N)
    (hN : ∫ z, (‖z - a‖ * ‖curl Ψ z‖) ^ 2 ≤ N ^ 2) :
    |∫ u in Ω, (inner ℝ (E u) (Ψ u) : ℝ)| ≤ 2 * N * √(∫ u in Ω, ‖E u‖ ^ 2) := by
  have hv : Good (0 : E3) := Or.inl rfl
  set e := √(∫ u in Ω, ‖E u‖ ^ 2) with he
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  set G : ℝ → ℝ := fun t => ∫ u in Ω, (inner ℝ (E u) (Mm 0 t (Ψ (Am a 0 t u))) : ℝ) with hG
  have hG1 : G 1 = ∫ u in Ω, (inner ℝ (E u) (Ψ u) : ℝ) := by simp [hG, Am, Mm]
  have hdet : ∀ s : ℝ, s ^ 2 * (s + (1 - s) * ‖(0 : E3)‖ ^ 2) = s ^ 3 := by intro s; simp; ring
  have hP : ∀ z, Pm (0 : E3) (z - a) = z - a := by intro z; simp [Pm]
  have key : ∀ s, 1 ≤ s → ∃ d, HasDerivAt G d s ∧ |d| ≤ e * N * √((s ^ 3)⁻¹) := by
    intro s hs
    obtain ⟨d, h1, h2⟩ := hom_deriv hΩ hb hE hdiv hv hΨ hcs hs (by rw [hdet]; positivity) (hsupp s hs)
    refine ⟨d, h1, h2.trans ?_⟩
    rw [hdet]
    simp only [hP]
    rw [mul_assoc, ← he]
    refine mul_le_mul_of_nonneg_left ?_ he0
    have : N * √((s ^ 3)⁻¹) = √((s ^ 3)⁻¹ * N ^ 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hN0]; ring
    rw [this]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hN (by positivity))
  choose! G' hG'1 hG'2 using key
  have hbd : ∀ S, 1 ≤ S → |G 1| ≤ e * √(S⁻¹ * ∫ z, ‖Ψ z‖ ^ 2) + 2 * N * e := by
    intro S hS
    have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 1) (b := S)
      (f := fun t => G t - G 1) (f' := G')
      (B := fun t => e * N * (2 - 2 * (√t)⁻¹)) (B' := fun t => e * N * √((t ^ 3)⁻¹))
      (fun t ht => ((hG'1 t ht.1).continuousAt.sub continuousAt_const).continuousWithinAt)
      (fun t ht => ((hG'1 t ht.1).sub_const _).hasDerivWithinAt)
      (by simp)
      (by
        intro t ht
        have : (0 : ℝ) < √t := Real.sqrt_pos.2 (by linarith [ht.1])
        have h3 : ContinuousAt (fun t : ℝ => e * N * (2 - 2 * (√t)⁻¹)) t := by
          refine continuousAt_const.mul (continuousAt_const.sub (continuousAt_const.mul ?_))
          exact (Real.continuous_sqrt.continuousAt).inv₀ this.ne'
        exact h3.continuousWithinAt)
      (by
        intro t ht
        have ht0 : 0 < t := by linarith [ht.1]
        have hst : (0 : ℝ) < √t := Real.sqrt_pos.2 ht0
        have h3 := ((((Real.hasDerivAt_sqrt ht0.ne').inv hst.ne').const_mul 2).const_sub 2).const_mul (e * N)
        refine (h3.congr_deriv ?_).hasDerivWithinAt
        have h4 : t ^ 3 = (√t * t) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt ht0.le]; ring
        rw [h4, Real.sqrt_inv, Real.sqrt_sq (by positivity), Real.sq_sqrt ht0.le]
        field_simp)
      (fun t ht => hG'2 t ht.1)
      (right_mem_Icc.2 hS)
    have h2 := end_term hΩ hE (a := a) hv hΨ.continuous hcs hS (by rw [hdet]; positivity)
    rw [hdet] at h2
    have h3 : S ^ 2 * ((S ^ 3)⁻¹ * ∫ z, ‖Ψ z‖ ^ 2) = S⁻¹ * ∫ z, ‖Ψ z‖ ^ 2 := by
      have : S ≠ 0 := by linarith
      field_simp
    rw [h3] at h2
    have h4 : √(∫ u in Ω ∩ {u | Am a 0 S u ∈ tsupport Ψ}, ‖E u‖ ^ 2) ≤ e := by
      apply Real.sqrt_le_sqrt
      exact setIntegral_mono_set ((memLp_two_iff_integrable_sq_norm hE.1).1 hE)
        (Eventually.of_forall fun u => sq_nonneg _) (Eventually.of_forall fun u hu => hu.1)
    have h5 := mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg (S⁻¹ * ∫ z, ‖Ψ z‖ ^ 2))
    have h6 : e * N * (2 - 2 * (√S)⁻¹) ≤ 2 * N * e := by
      have : 0 ≤ e * N * (√S)⁻¹ := by positivity
      nlinarith
    simp only [Real.norm_eq_abs] at h1
    have h7 : |G S| ≤ _ := h2
    have h8 := abs_sub_abs_le_abs_sub (G 1) (G S)
    rw [abs_sub_comm] at h8
    linarith
  rw [← hG1]
  have hlim : Tendsto (fun S : ℝ => e * √(S⁻¹ * ∫ z, ‖Ψ z‖ ^ 2) + 2 * N * e) atTop
      (𝓝 (e * √(0 * ∫ z, ‖Ψ z‖ ^ 2) + 2 * N * e)) := by
    refine Tendsto.add_const _ (Tendsto.const_mul _ ?_)
    exact (Real.continuous_sqrt.tendsto _).comp (tendsto_inv_atTop_zero.mul_const _)
  simp only [zero_mul, Real.sqrt_zero, mul_zero, zero_add] at hlim
  exact ge_of_tendsto hlim ((eventually_ge_atTop 1).mono hbd)

theorem hom_line {Ω : Set E3} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {E : E3 → E3}
    (hE : MemLp E 2 (volume.restrict Ω)) (hdiv : IsDivFree Ω E) {a v : E3} (hv1 : ‖v‖ = 1)
    {Ψ : E3 → E3} (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ) (hcs : HasCompactSupport Ψ) {S : ℝ} (hS : 1 ≤ S)
    (hsupp : ∀ s, 1 ≤ s → ∀ u, Am a v s u ∈ tsupport Ψ → u ∈ Ω) {N : ℝ} (hN0 : 0 ≤ N)
    (hN : ∫ z, (‖Pm v (z - a)‖ * ‖curl Ψ z‖) ^ 2 ≤ N ^ 2) :
    |∫ u in Ω, (inner ℝ (E u) (Ψ u) : ℝ)| ≤
      √(∫ u in Ω ∩ {u | Am a v S u ∈ tsupport Ψ}, ‖E u‖ ^ 2) * √(∫ z, ‖Ψ z‖ ^ 2) +
      N * Real.log S * √(∫ u in Ω, ‖E u‖ ^ 2) := by
  have hv : Good v := Or.inr hv1
  set e := √(∫ u in Ω, ‖E u‖ ^ 2) with he
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  set G : ℝ → ℝ := fun t => ∫ u in Ω, (inner ℝ (E u) (Mm v t (Ψ (Am a v t u))) : ℝ) with hG
  have hG1 : G 1 = ∫ u in Ω, (inner ℝ (E u) (Ψ u) : ℝ) := by simp [hG, Am, Mm]
  have hdet : ∀ s : ℝ, s ^ 2 * (s + (1 - s) * ‖v‖ ^ 2) = s ^ 2 := by intro s; rw [hv1]; ring
  have key : ∀ s, 1 ≤ s → ∃ d, HasDerivAt G d s ∧ |d| ≤ e * N * s⁻¹ := by
    intro s hs
    obtain ⟨d, h1, h2⟩ := hom_deriv hΩ hb hE hdiv hv hΨ hcs hs (by rw [hdet]; positivity) (hsupp s hs)
    refine ⟨d, h1, h2.trans ?_⟩
    rw [hdet, mul_assoc, ← he]
    refine mul_le_mul_of_nonneg_left ?_ he0
    have : N * s⁻¹ = √((s ^ 2)⁻¹ * N ^ 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hN0, Real.sqrt_inv, Real.sqrt_sq (by linarith)]
      ring
    rw [this]
    exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hN (by positivity))
  choose! G' hG'1 hG'2 using key
  have h1 := image_norm_le_of_norm_deriv_right_le_deriv_boundary' (a := 1) (b := S)
    (f := fun t => G t - G 1) (f' := G')
    (B := fun t => e * N * Real.log t) (B' := fun t => e * N * t⁻¹)
    (fun t ht => ((hG'1 t ht.1).continuousAt.sub continuousAt_const).continuousWithinAt)
    (fun t ht => ((hG'1 t ht.1).sub_const _).hasDerivWithinAt)
    (by simp)
    (by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      exact (continuousAt_const.mul (Real.continuousAt_log ht0)).continuousWithinAt)
    (by
      intro t ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      exact ((Real.hasDerivAt_log ht0).const_mul (e * N)).hasDerivWithinAt)
    (fun t ht => hG'2 t ht.1)
    (right_mem_Icc.2 hS)
  have h2 := end_term hΩ hE (a := a) hv hΨ.continuous hcs hS (by rw [hdet]; positivity)
  rw [hdet] at h2
  have h3 : S ^ 2 * ((S ^ 2)⁻¹ * ∫ z, ‖Ψ z‖ ^ 2) = ∫ z, ‖Ψ z‖ ^ 2 := by
    have : S ≠ 0 := by linarith
    field_simp
  rw [h3] at h2
  simp only [Real.norm_eq_abs] at h1
  have h7 : |G S| ≤ _ := h2
  have h8 := abs_sub_abs_le_abs_sub (G 1) (G S)
  rw [abs_sub_comm] at h8
  rw [← hG1]
  have h9 : e * N * Real.log S = N * Real.log S * e := by ring
  linarith

theorem cubeVol : volume {y : E3 | ∀ i, y i ∈ Icc (0 : ℝ) 1} = 1 := by
  have h := (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage
    (s := Icc (0 : Fin 3 → ℝ) 1) measurableSet_Icc.nullMeasurableSet
  have e : {y : E3 | ∀ i, y i ∈ Icc (0 : ℝ) 1} = (@WithLp.ofLp 2 (Fin 3 → ℝ)) ⁻¹' (Icc 0 1) := by
    ext y
    simp only [mem_setOf_eq, mem_preimage, mem_Icc, Pi.le_def, Pi.zero_apply, Pi.one_apply]
    exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2⟩, fun h i => ⟨h.1 i, h.2 i⟩⟩
  rw [e, h, Real.volume_Icc_pi]
  simp

noncomputable def LL (a b c : E3) : E3 →L[ℝ] E3 :=
  (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).smulRight a +
  (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).smulRight b +
  (EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).smulRight c

theorem LL_apply (a b c y : E3) : LL a b c y = y 0 • a + y 1 • b + y 2 • c := by simp [LL]

theorem det_LL (a b c : E3) : LinearMap.det (LL a b c : E3 →ₗ[ℝ] E3) =
    (a 1 * b 2 - a 2 * b 1) * c 0 + (a 2 * b 0 - a 0 * b 2) * c 1 + (a 0 * b 1 - a 1 * b 0) * c 2 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply]
  simp [LL_apply]
  ring

theorem conv3 {Ω : Set E3} (h : Convex ℝ Ω) {A B C : E3} (hA : A ∈ Ω) (hB : B ∈ Ω) (hC : C ∈ Ω)
    {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (habc : a + b + c = 1) :
    a • A + b • B + c • C ∈ Ω := by
  have := h.sum_mem (t := Finset.univ) (w := ![a, b, c]) (z := ![A, B, C])
    (by intro i _; fin_cases i <;> simpa) (by simp [Fin.sum_univ_three, habc])
    (by intro i _; fin_cases i <;> simpa)
  simpa [Fin.sum_univ_three] using this

set_option maxHeartbeats 2000000 in
theorem per_lower {Ω : Set E3} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) (hb : Bornology.IsBounded Ω)
    (hne : Ω.Nonempty) {p v n : E3} {ℓ w x : ℝ} (hv : ‖v‖ = 1) (hn : ‖n‖ = 1)
    (hvn : (inner ℝ v n : ℝ) = 0) (hℓ : 0 < ℓ) (hw : 0 < w) (hp : p ∈ closure Ω)
    (hq : p + ℓ • v ∈ closure Ω) (hm : p + x • v + w • n ∈ closure Ω) :
    ENNReal.ofReal (ℓ * w / 64) ≤ perimeter Ω := by
  obtain ⟨o, ho⟩ := hne
  have hmid : ∀ y ∈ closure Ω, (1 / 2 : ℝ) • y + (1 / 2 : ℝ) • o ∈ Ω := by
    intro y hy
    have := hconv.combo_closure_interior_mem_interior hy (by rwa [hΩ.interior_eq] : o ∈ interior Ω)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    rwa [hΩ.interior_eq] at this
  set c0 := (1 / 2 : ℝ) • p + (1 / 2 : ℝ) • o with hc0
  have h0 := hmid _ hp
  have h1 := hmid _ hq
  have h2 := hmid _ hm
  obtain ⟨d0, hd0, hB0⟩ := Metric.isOpen_iff.1 hΩ _ h0
  obtain ⟨d1, hd1, hB1⟩ := Metric.isOpen_iff.1 hΩ _ h1
  obtain ⟨d2, hd2, hB2⟩ := Metric.isOpen_iff.1 hΩ _ h2
  obtain ⟨δ, hδ, hδ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < d0 ∧ δ < d1 ∧ δ < d2 :=
    ⟨min d0 (min d1 d2) / 2, by positivity,
      by have := min_le_left d0 (min d1 d2); have : 0 < min d0 (min d1 d2) := by positivity
         linarith,
      by have := (min_le_right d0 (min d1 d2)).trans (min_le_left d1 d2)
         have : 0 < min d0 (min d1 d2) := by positivity
         linarith,
      by have := (min_le_right d0 (min d1 d2)).trans (min_le_right d1 d2)
         have : 0 < min d0 (min d1 d2) := by positivity
         linarith⟩
  set ν : E3 := !₂[v 1 * n 2 - v 2 * n 1, v 2 * n 0 - v 0 * n 2, v 0 * n 1 - v 1 * n 0] with hν
  have ν0 : ν 0 = v 1 * n 2 - v 2 * n 1 := by simp [hν]
  have ν1 : ν 1 = v 2 * n 0 - v 0 * n 2 := by simp [hν]
  have ν2 : ν 2 = v 0 * n 1 - v 1 * n 0 := by simp [hν]
  have hv2 := nsq3 v
  have hn2 := nsq3 n
  rw [hv] at hv2
  rw [hn] at hn2
  rw [inner3] at hvn
  have hνsq : ν 0 ^ 2 + ν 1 ^ 2 + ν 2 ^ 2 = 1 := by
    rw [ν0, ν1, ν2]
    linear_combination (-(n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2)) * hv2 - hn2 - (v 0 * n 0 + v 1 * n 1 + v 2 * n 2) * hvn
  have hν1 : ‖ν‖ = 1 := by
    have := nsq3 ν
    rw [hνsq] at this
    nlinarith [norm_nonneg ν]
  have hνv : (inner ℝ ν v : ℝ) = 0 := by rw [inner3, ν0, ν1, ν2]; ring
  have hνn : (inner ℝ ν n : ℝ) = 0 := by rw [inner3, ν0, ν1, ν2]; ring
  -- the slab
  set L := LL ((ℓ / 4) • v) ((1 / 4 : ℝ) • (x • v + w • n)) (δ • ν) with hL
  set Q := {y : E3 | ∀ i, y i ∈ Icc (0 : ℝ) 1} with hQ
  set B := (fun y => c0 + y) '' (L '' Q) with hB
  have hdet : LinearMap.det (L : E3 →ₗ[ℝ] E3) = ℓ * w * δ / 16 := by
    rw [hL, det_LL]
    simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]
    have : ν 0 ^ 2 + ν 1 ^ 2 + ν 2 ^ 2 = 1 := hνsq
    linear_combination (ℓ * w * δ / 16) * this - (ℓ * w * δ / 16) * (ν 0 * ν0 + ν 1 * ν1 + ν 2 * ν2)
  have hQc : IsCompact Q := by
    apply Metric.isCompact_of_isClosed_isBounded
    · rw [hQ]
      have : {y : E3 | ∀ i, y i ∈ Icc (0 : ℝ) 1} = ⋂ i, {y : E3 | y i ∈ Icc (0 : ℝ) 1} := by
        ext y; simp
      rw [this]
      exact isClosed_iInter fun i => isClosed_Icc.preimage (EuclideanSpace.proj i : E3 →L[ℝ] ℝ).continuous
    · refine (Metric.isBounded_closedBall (x := (0 : E3)) (r := 2)).subset fun y hy => ?_
      rw [mem_closedBall_zero_iff]
      have h3 := nsq3 y
      have a0 := hy 0
      have a1 := hy 1
      have a2 := hy 2
      have : ‖y‖ ^ 2 ≤ 2 ^ 2 := by
        rw [h3]
        have b0 : y 0 ^ 2 ≤ 1 := pow_le_one₀ a0.1 a0.2
        have b1 : y 1 ^ 2 ≤ 1 := pow_le_one₀ a1.1 a1.2
        have b2 : y 2 ^ 2 ≤ 1 := pow_le_one₀ a2.1 a2.2
        linarith
      exact le_of_sq_le_sq this (by norm_num)
  have hBc : IsCompact B := (hQc.image L.continuous).image (by fun_prop)
  have hvol : volume B = ENNReal.ofReal (ℓ * w * δ / 16) := by
    have e1 : B = (fun y => c0 + y) '' (L '' Q) := rfl
    have e2 : volume (L '' Q) = ENNReal.ofReal |LinearMap.det (L : E3 →ₗ[ℝ] E3)| * volume Q :=
      Measure.addHaar_image_linearMap volume (L : E3 →ₗ[ℝ] E3) Q
    rw [e1, image_add_left, measure_preimage_add, e2, hdet, cubeVol, mul_one,
      abs_of_pos (by positivity)]
  have hBmem : ∀ z ∈ B, z ∈ Ω ∧ 0 ≤ (inner ℝ ν (z - c0) : ℝ) ∧ (inner ℝ ν (z - c0) : ℝ) ≤ δ := by
    rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    have a0 := hy 0
    have a1 := hy 1
    have a2 := hy 2
    have hin : (inner ℝ ν (c0 + L y - c0) : ℝ) = y 2 * δ := by
      rw [add_sub_cancel_left, hL, LL_apply]
      simp only [inner_add_right, inner_smul_right, hνv, hνn]
      rw [real_inner_self_eq_norm_sq, hν1]; ring
    refine ⟨?_, ?_, ?_⟩
    · have hsh : ∀ {d : ℝ} {c : E3}, Metric.ball c d ⊆ Ω → δ < d → c + (y 2 * δ) • ν ∈ Ω := by
        intro d c hc hdd
        apply hc
        rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, hν1, mul_one,
          Real.norm_of_nonneg (mul_nonneg a2.1 hδ.le)]
        nlinarith [a2.2]
      have := conv3 hconv (hsh hB0 hδ0) (hsh hB1 hδ1) (hsh hB2 hδ2)
        (a := 1 - y 0 / 2 - y 1 / 2) (b := y 0 / 2) (c := y 1 / 2)
        (by linarith [a0.2, a1.2]) (by linarith [a0.1]) (by linarith [a1.1]) (by ring)
      convert this using 1
      simp only [hL, LL_apply, hc0]
      module
    · simp only
      rw [hin]; exact mul_nonneg a2.1 hδ.le
    · simp only
      rw [hin]; nlinarith [a2.2]
  -- the field
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 < R ∧ Ω ⊆ Metric.ball 0 R := by
    obtain ⟨R, hR⟩ := hb.subset_ball 0
    exact ⟨max R 1, by positivity, hR.trans (Metric.ball_subset_ball (le_max_left _ _))⟩
  let ζ : ContDiffBump (0 : E3) := ⟨R, R + 1, hR0, by linarith⟩
  set ψ : E3 → ℝ := fun z => (1 / 2) * Real.arctan ((inner ℝ ν (z - c0)) / δ) with hψ
  have hψs : ContDiff ℝ 1 ψ := by
    apply contDiff_const.mul
    apply Real.contDiff_arctan.comp
    exact (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)).div_const δ
  set Φ : E3 → E3 := fun z => (ζ z * ψ z) • ν with hΦ
  have hΦs : ContDiff ℝ 1 Φ := (ζ.contDiff.mul hψs).smul contDiff_const
  have hΦc : HasCompactSupport Φ := (ζ.hasCompactSupport.mul_right).smul_right
  have hΦ1 : ∀ z, ‖Φ z‖ ≤ 1 := by
    intro z
    have b1 : |ζ z| ≤ 1 := by rw [abs_of_nonneg ζ.nonneg]; exact ζ.le_one
    have b2 : |ψ z| ≤ 1 := by
      have h3 := Real.arctan_lt_pi_div_two ((inner ℝ ν (z - c0)) / δ)
      have h4 := Real.neg_pi_div_two_lt_arctan ((inner ℝ ν (z - c0)) / δ)
      have h5 := Real.pi_lt_four
      rw [abs_le]
      constructor <;> simp only [hψ] <;> linarith
    rw [hΦ, norm_smul, hν1, mul_one, norm_mul]
    exact mul_le_one₀ b1 (abs_nonneg _) b2
  set g : E3 → ℝ := fun z => (1 / 2) * (1 / (1 + ((inner ℝ ν (z - c0)) / δ) ^ 2) * (1 / δ)) with hg
  have hdivΦ : ∀ z ∈ Ω, divergence Φ z = g z := by
    intro z hz
    have hev : Φ =ᶠ[𝓝 z] fun y => ψ y • ν := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (hR hz)] with y hy
      have : ζ y = 1 := ζ.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)
      simp only [hΦ, this, one_mul]
    have hψd : HasFDerivAt ψ ((g z) • innerSL ℝ ν) z := by
      have i1 : HasFDerivAt (fun y : E3 => (inner ℝ ν (y - c0) : ℝ)) (innerSL ℝ ν) z :=
        (innerSL ℝ ν).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const c0)
      have i2 : HasDerivAt (fun t : ℝ => (1 / 2) * Real.arctan (t / δ)) (g z) (inner ℝ ν (z - c0)) :=
        (((Real.hasDerivAt_arctan _).comp _ ((hasDerivAt_id _).div_const δ))).const_mul (1 / 2)
      exact HasDerivAt.comp_hasFDerivAt (h₂ := fun t : ℝ => (1 / 2) * Real.arctan (t / δ)) z i2 i1
    have hfd : fderiv ℝ Φ z = ((g z) • innerSL ℝ ν).smulRight ν := by
      rw [hev.fderiv_eq]; exact (hψd.smul_const ν).fderiv
    have hpd : ∀ i j, pd Φ i j z = g z * ν i * ν j := by
      intro i j
      unfold pd
      rw [hfd]
      fin_cases i <;> simp [inner3]
    unfold divergence
    rw [hpd, hpd, hpd]
    linear_combination (g z) * hνsq
  have hgc : Continuous g := by
    refine continuous_const.mul ((continuous_const.div (by fun_prop) ?_).mul continuous_const)
    intro z; positivity
  have hgi : IntegrableOn g Ω :=
    (hgc.continuousOn.integrableOn_compact hb.isCompact_closure).mono_set subset_closure
  have hBO : B ⊆ Ω := fun z hz => (hBmem z hz).1
  have hfinal : ℓ * w / 64 ≤ ∫ z in Ω, divergence Φ z := by
    rw [setIntegral_congr_fun hΩ.measurableSet hdivΦ]
    have hg0 : ∀ z, 0 ≤ g z := fun z => by simp only [hg]; positivity
    refine le_trans ?_ (setIntegral_mono_set hgi (Eventually.of_forall hg0) (Eventually.of_forall hBO))
    have hgB : ∀ z ∈ B, 1 / (4 * δ) ≤ g z := by
      intro z hz
      obtain ⟨_, b1, b2⟩ := hBmem z hz
      have b3 : (inner ℝ ν (z - c0) : ℝ) / δ ≤ 1 := (div_le_one hδ).2 b2
      have b4 : 0 ≤ (inner ℝ ν (z - c0) : ℝ) / δ := div_nonneg b1 hδ.le
      have b5 : 1 / 2 ≤ 1 / (1 + ((inner ℝ ν (z - c0) : ℝ) / δ) ^ 2) := by
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      have : 1 / (4 * δ) = (1 / 2) * ((1 / 2) * (1 / δ)) := by field_simp; norm_num
      rw [this]
      simp only [hg]
      have : 0 ≤ 1 / δ := by positivity
      nlinarith [mul_le_mul_of_nonneg_right b5 this]
    have hreal : volume.real B = ℓ * w * δ / 16 := by
      rw [Measure.real, hvol, ENNReal.toReal_ofReal (by positivity)]
    have hcint : ∫ _ in B, (1 / (4 * δ)) = ℓ * w / 64 := by
      rw [setIntegral_const, hreal, smul_eq_mul]; field_simp; norm_num
    rw [← hcint]
    exact setIntegral_mono_on (integrableOn_const hBc.measure_lt_top.ne) (hgi.mono_set hBO)
      hBc.measurableSet hgB
  refine (ENNReal.ofReal_le_ofReal hfinal).trans ?_
  exact le_iSup_of_le Φ (le_iSup_of_le hΦs (le_iSup_of_le hΦc (le_iSup_of_le hΦ1 le_rfl)))

theorem diam_attained {K : Set E3} (hK : IsCompact K) (hKne : K.Nonempty) : ∃ p ∈ K, ∃ q ∈ K,
    ∀ a ∈ K, ∀ b ∈ K, ‖b - a‖ ≤ ‖q - p‖ := by
  have hc : Continuous (fun y : E3 × E3 => ‖y.2 - y.1‖) :=
    continuous_norm.comp (continuous_snd.sub continuous_fst)
  obtain ⟨x, hx, hmax⟩ := (hK.prod hK).exists_isMaxOn (hKne.prod hKne) hc.continuousOn
  refine ⟨x.1, hx.1, x.2, hx.2, fun a ha b hb => ?_⟩
  have h1 : (a, b) ∈ K ×ˢ K := mk_mem_prod ha hb
  exact isMaxOn_iff.1 hmax (a, b) h1

set_option maxHeartbeats 2000000 in
theorem geo {Ω : Set E3} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hne : Ω.Nonempty) :
    ∃ (p v n : E3) (ℓ w x : ℝ), ‖v‖ = 1 ∧ ‖n‖ = 1 ∧ (inner ℝ v n : ℝ) = 0 ∧ 0 < w ∧ w ≤ ℓ ∧
      0 ≤ x ∧ x ≤ ℓ ∧ p ∈ closure Ω ∧ p + ℓ • v ∈ closure Ω ∧ p + x • v + w • n ∈ closure Ω ∧
      ∀ z ∈ closure Ω, 0 ≤ (inner ℝ v (z - p) : ℝ) ∧ (inner ℝ v (z - p) : ℝ) ≤ ℓ ∧
        ‖Pm v (z - p)‖ ≤ w ∧ ‖z - p‖ ≤ ℓ := by
  have hK := hb.isCompact_closure
  have hKne : (closure Ω).Nonempty := hne.closure
  obtain ⟨p, hp, q, hq, hmax'⟩ := diam_attained hK hKne
  obtain ⟨o, ho⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hΩ o ho
  have hin : ∀ i : Fin 3, o + (r / 2) • EuclideanSpace.single i (1 : ℝ) ∈ closure Ω := by
    intro i
    apply subset_closure
    apply hball
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul]
    simp only [EuclideanSpace.norm_single, Real.norm_eq_abs, abs_one, mul_one]
    rw [abs_of_pos (by positivity)]; linarith
  have ho' := subset_closure ho
  set ℓ := ‖q - p‖ with hℓ
  have hℓ0 : 0 < ℓ := by
    have := hmax' o ho' _ (hin 0)
    rw [add_sub_cancel_left, norm_smul] at this
    simp only [EuclideanSpace.norm_single, Real.norm_eq_abs, abs_one, mul_one] at this
    rw [abs_of_pos (by positivity)] at this
    linarith
  set v : E3 := ℓ⁻¹ • (q - p) with hv
  have hv1 : ‖v‖ = 1 := by
    rw [hv, norm_smul, Real.norm_of_nonneg (by positivity), ← hℓ]; field_simp
  have hqv : p + ℓ • v = q := by
    rw [hv, smul_smul, mul_inv_cancel₀ hℓ0.ne', one_smul]; abel
  clear_value v
  have hvv : (inner ℝ v v : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hv1]; norm_num
  obtain ⟨m, hm, hmm⟩ := hK.exists_isMaxOn hKne (f := fun z : E3 => ‖Pm v (z - p)‖)
    (by unfold Pm; fun_prop)
  have hmm' : ∀ z ∈ closure Ω, ‖Pm v (z - p)‖ ≤ ‖Pm v (m - p)‖ := fun z hz => hmm hz
  set w := ‖Pm v (m - p)‖ with hw
  have hx1 : ∀ z ∈ closure Ω, 0 ≤ (inner ℝ v (z - p) : ℝ) ∧ (inner ℝ v (z - p) : ℝ) ≤ ℓ := by
    intro z hz
    constructor
    · have h1 := real_inner_le_norm v (q - z)
      rw [hv1, one_mul] at h1
      have h2 := hmax' z hz q hq
      have h3 : (inner ℝ v (q - z) : ℝ) = ℓ - inner ℝ v (z - p) := by
        have : q - z = ℓ • v - (z - p) := by rw [← hqv]; abel
        rw [this, inner_sub_right, inner_smul_right, hvv, mul_one]
      linarith
    · have h1 := real_inner_le_norm v (z - p)
      rw [hv1, one_mul] at h1
      exact h1.trans (hmax' p hp z hz)
  have hpy : ∀ y : E3, ‖Pm v y‖ ≤ ‖y‖ := by
    intro y
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have : ‖Pm v y‖ ^ 2 = ‖y‖ ^ 2 - (inner ℝ v y) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, Pm]
      simp only [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, conj_trivial, hvv]
      rw [real_inner_comm v y]; ring
    rw [this]; nlinarith [sq_nonneg (inner ℝ v y : ℝ)]
  have hw0 : 0 < w := by
    by_contra hcon
    have hw00 : w = 0 := le_antisymm (not_lt.1 hcon) (norm_nonneg _)
    have hz0 : ∀ z ∈ closure Ω, Pm v (z - p) = 0 := by
      intro z hz
      have := hmm' z hz
      rw [hw00] at this
      exact norm_le_zero_iff.1 this
    have h1 : ∀ i : Fin 3, v i ^ 2 = 1 := by
      intro i
      have e1 := hz0 _ (hin i)
      have e2 := hz0 _ ho'
      have e3 : Pm v (o + (r / 2) • EuclideanSpace.single i (1 : ℝ) - p) =
          Pm v (o - p) + (r / 2) • Pm v (EuclideanSpace.single i (1 : ℝ)) := by
        have : o + (r / 2) • EuclideanSpace.single i (1 : ℝ) - p =
          (o - p) + (r / 2) • EuclideanSpace.single i (1 : ℝ) := by abel
        rw [this]
        simp only [Pm, inner_add_right, inner_smul_right]
        module
      rw [e1, e2, zero_add] at e3
      have e4 : Pm v (EuclideanSpace.single i (1 : ℝ)) = 0 :=
        (smul_eq_zero.1 e3.symm).resolve_left (by positivity)
      have e6 : (inner ℝ v (EuclideanSpace.single i (1 : ℝ)) : ℝ) = v i := by
        fin_cases i <;> simp [inner3]
      have e7 : (Pm v (EuclideanSpace.single i (1 : ℝ))) i = 1 - v i * v i := by
        rw [Pm, PiLp.sub_apply, PiLp.smul_apply, e6]; simp
      rw [e4, PiLp.zero_apply] at e7
      linarith [sq (v i)]
    have h2 := nsq3 v
    rw [hv1, h1, h1, h1] at h2
    norm_num at h2
  refine ⟨p, v, w⁻¹ • Pm v (m - p), ℓ, w, inner ℝ v (m - p), hv1, ?_, ?_, hw0, ?_, (hx1 m hm).1,
    (hx1 m hm).2, hp, by rw [hqv]; exact hq, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (by positivity), ← hw]; field_simp
  · rw [inner_smul_right, Pm, inner_sub_right, inner_smul_right, hvv]; ring
  · exact (hpy _).trans (hmax' p hp m hm)
  · rw [smul_smul w w⁻¹, mul_inv_cancel₀ hw0.ne', one_smul]
    have : p + (inner ℝ v (m - p) : ℝ) • v + Pm v (m - p) = m := by rw [Pm]; abel
    rw [this]; exact hm
  · intro z hz
    exact ⟨(hx1 z hz).1, (hx1 z hz).2, hmm' z hz, hmax' p hp z hz⟩


set_option maxHeartbeats 2000000 in
theorem cutoff : ∃ C : ℝ, 0 < C ∧ ∀ h k : ℝ, 0 < h → 1 < k → ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
    (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x, 0 ≤ x → x ≤ h → χ x = 0) ∧ (∀ x, k * h ≤ x → χ x = 1) ∧
    (∀ x, |x| * |deriv χ x| ≤ C / Real.log k) ∧ (∀ x, h * |deriv χ x| ≤ C / Real.log k) := by
  have hθ : ContDiff ℝ (⊤ : ℕ∞) Real.smoothTransition := Real.smoothTransition.contDiff
  have hθ' : Continuous (deriv Real.smoothTransition) := hθ.continuous_deriv (by simp)
  obtain ⟨C0, hC0⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 2)).exists_bound_of_continuousOn hθ'.continuousOn
  have hC : ∀ t, |deriv Real.smoothTransition t| ≤ max C0 1 := by
    intro t
    by_cases h1 : t < 0
    · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [Iio_mem_nhds h1] with s hs
        exact Real.smoothTransition.zero_of_nonpos (le_of_lt hs)
      rw [this.deriv_eq]; simp
    · by_cases h2 : 1 < t
      · have : Real.smoothTransition =ᶠ[𝓝 t] fun _ => 1 := by
          filter_upwards [Ioi_mem_nhds h2] with s hs
          exact Real.smoothTransition.one_of_one_le (le_of_lt hs)
        rw [this.deriv_eq]; simp
      · exact (hC0 t ⟨by linarith [not_lt.1 h1], by linarith [not_lt.1 h2]⟩).trans (le_max_left _ _)
  refine ⟨max C0 1, by positivity, fun h k hh hk => ?_⟩
  have hlk : 0 < Real.log k := Real.log_pos hk
  set χ : ℝ → ℝ := fun x => Real.smoothTransition (Real.log (x / h) / Real.log k) with hχ
  have hsmall : ∀ x, |x| ≤ h → χ x = 0 := by
    intro x hx
    apply Real.smoothTransition.zero_of_nonpos
    apply div_nonpos_of_nonpos_of_nonneg _ hlk.le
    rw [← Real.log_abs]
    apply Real.log_nonpos (abs_nonneg _)
    rw [abs_div, abs_of_pos hh]
    exact (div_le_one hh).2 hx
  have hnear : ∀ x, |x| < h → χ =ᶠ[𝓝 x] fun _ => 0 := by
    intro x hx
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
    exact hsmall y (le_of_lt hy)
  have hder : ∀ x, x ≠ 0 → |x| * |deriv χ x| ≤ max C0 1 / Real.log k := by
    intro x hx
    have h1 : HasDerivAt (fun x => Real.log (x / h) / Real.log k) ((1 / h / (x / h)) / Real.log k) x := by
      have := (((hasDerivAt_id x).div_const h).log (div_ne_zero hx hh.ne')).div_const (Real.log k)
      simpa using this
    have h2 := ((hθ.differentiable (by simp)) (Real.log (x / h) / Real.log k)).hasDerivAt.comp x h1
    have h3 : deriv χ x = _ := h2.deriv
    rw [h3, abs_mul]
    have h4 : |1 / h / (x / h) / Real.log k| = 1 / |x| / Real.log k := by
      rw [abs_div, abs_of_pos hlk]
      congr 1
      rw [show 1 / h / (x / h) = 1 / x by field_simp, abs_div, abs_one]
    rw [h4]
    have h5 : 0 < |x| := abs_pos.2 hx
    have h6 : |x| * (|deriv Real.smoothTransition (Real.log (x / h) / Real.log k)| * (1 / |x| / Real.log k)) =
        |deriv Real.smoothTransition (Real.log (x / h) / Real.log k)| / Real.log k := by
      field_simp
    rw [h6]
    exact div_le_div_of_nonneg_right (hC _) hlk.le
  refine ⟨χ, ?_, fun x => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    fun x h0 h1 => hsmall x (by rwa [abs_of_nonneg h0]), ?_, ?_, ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = 0
    · subst hx
      exact contDiffAt_const.congr_of_eventuallyEq (hnear 0 (by simpa using hh))
    · apply hθ.contDiffAt.comp
      apply ContDiffAt.div_const
      apply ContDiffAt.log
      · fun_prop
      · exact div_ne_zero hx hh.ne'
  · intro x hx
    apply Real.smoothTransition.one_of_one_le
    rw [one_le_div hlk]
    apply Real.log_le_log (by linarith)
    rwa [le_div_iff₀ hh]
  · intro x
    by_cases hx : x = 0
    · subst hx
      simp only [abs_zero, zero_mul]; positivity
    · exact hder x hx
  · intro x
    by_cases hx : |x| < h
    · rw [(hnear x hx).deriv_eq]; simp; positivity
    · have hx' := not_lt.1 hx
      have hx0 : x ≠ 0 := by
        rintro rfl; simp at hx'; linarith
      exact (mul_le_mul_of_nonneg_right hx' (abs_nonneg _)).trans (hder x hx0)

/-- The curl of a product with a function of one linear variable. -/
theorem curl_mul_le {Ψ : E3 → E3} {f : E3 → ℝ} {z v : E3} {c : ℝ} (hv : ‖v‖ = 1)
    (hf : HasFDerivAt f (c • innerSL ℝ v) z) (hΨ : DifferentiableAt ℝ Ψ z) :
    ‖curl (fun y => f y • Ψ y) z‖ ≤ |f z| * ‖curl Ψ z‖ + |c| * ‖Ψ z‖ := by
  have hpd : ∀ i j, pd (fun y => f y • Ψ y) i j z = f z * pd Ψ i j z + c * v i * Ψ z j := by
    intro i j
    unfold pd
    have h0 : fderiv ℝ (fun y => f y • Ψ y) z = _ := (hf.smul hΨ.hasFDerivAt).fderiv
    rw [h0]
    fin_cases i <;> simp [inner3]
  set W : E3 := !₂[v 1 * Ψ z 2 - v 2 * Ψ z 1, v 2 * Ψ z 0 - v 0 * Ψ z 2, v 0 * Ψ z 1 - v 1 * Ψ z 0] with hW
  have e : curl (fun y => f y • Ψ y) z = f z • curl Ψ z + c • W := by
    unfold curl
    simp only [hpd, hW]
    ext i; fin_cases i <;> simp <;> ring
  have hWn : ‖W‖ ≤ ‖Ψ z‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    have h1 : ‖W‖ ^ 2 = (v 1 * Ψ z 2 - v 2 * Ψ z 1) ^ 2 + (v 2 * Ψ z 0 - v 0 * Ψ z 2) ^ 2 +
        (v 0 * Ψ z 1 - v 1 * Ψ z 0) ^ 2 := by rw [nsq3]; simp [hW]
    have hv2 := nsq3 v
    rw [hv] at hv2
    rw [h1, nsq3 (Ψ z)]
    nlinarith [sq_nonneg (v 0 * Ψ z 0 + v 1 * Ψ z 1 + v 2 * Ψ z 2)]
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
  gcongr

theorem curl_cont_int {Ψ : E3 → E3} (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ) (hcs : HasCompactSupport Ψ) :
    Integrable (fun z => ‖curl Ψ z‖ ^ 2) := by
  apply ((contDiff_curl hΨ).norm.pow 2).integrable_of_hasCompactSupport
  apply hcs.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport Ψ)
  intro z hz
  by_contra h
  apply hz
  simp [curl_zero h]

theorem sq_int {Ψ : E3 → E3} (hΨ : Continuous Ψ) (hcs : HasCompactSupport Ψ) :
    Integrable (fun z => ‖Ψ z‖ ^ 2) := by
  apply (hΨ.norm.pow 2).integrable_of_hasCompactSupport
  apply hcs.of_isClosed_subset (isClosed_tsupport _)
  apply closure_minimal _ (isClosed_tsupport Ψ)
  intro z hz
  by_contra h
  apply hz
  simp [image_eq_zero_of_notMem_tsupport h]

/-- From a pointwise bound on the integrand of `N` to the bound needed in `hom_cone`, `hom_line`. -/
theorem N_bound {Ψ Ξ : E3 → E3} (hΨ : ContDiff ℝ (⊤ : ℕ∞) Ψ) (hcs : HasCompactSupport Ψ)
    (ρ : E3 → ℝ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hρ : ∀ z, 0 ≤ ρ z)
    (h : ∀ z, ρ z * ‖curl Ξ z‖ ≤ A * ‖curl Ψ z‖ + B * ‖Ψ z‖) :
    ∫ z, (ρ z * ‖curl Ξ z‖) ^ 2 ≤
      (2 * (A * √(∫ z, ‖curl Ψ z‖ ^ 2) + B * √(∫ z, ‖Ψ z‖ ^ 2))) ^ 2 := by
  have i1 := curl_cont_int hΨ hcs
  have i2 := sq_int hΨ.continuous hcs
  have i3 : Integrable (fun z => 2 * A ^ 2 * ‖curl Ψ z‖ ^ 2 + 2 * B ^ 2 * ‖Ψ z‖ ^ 2) :=
    (i1.const_mul _).add (i2.const_mul _)
  have h1 : ∫ z, (ρ z * ‖curl Ξ z‖) ^ 2 ≤ ∫ z, (2 * A ^ 2 * ‖curl Ψ z‖ ^ 2 + 2 * B ^ 2 * ‖Ψ z‖ ^ 2) := by
    apply integral_mono_of_nonneg (Eventually.of_forall fun z => sq_nonneg _) i3
    refine Eventually.of_forall fun z => ?_
    have h2 := pow_le_pow_left₀ (mul_nonneg (hρ z) (norm_nonneg _)) (h z) 2
    simp only
    nlinarith [sq_nonneg (A * ‖curl Ψ z‖ - B * ‖Ψ z‖)]
  refine h1.trans ?_
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
  have c0 : 0 ≤ ∫ z, ‖curl Ψ z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  have y0 : 0 ≤ ∫ z, ‖Ψ z‖ ^ 2 := integral_nonneg fun z => sq_nonneg _
  have c1 := Real.sq_sqrt c0
  have y1 := Real.sq_sqrt y0
  have c2 := Real.sqrt_nonneg (∫ z, ‖curl Ψ z‖ ^ 2)
  have y2 := Real.sqrt_nonneg (∫ z, ‖Ψ z‖ ^ 2)
  set c := √(∫ z, ‖curl Ψ z‖ ^ 2)
  set y := √(∫ z, ‖Ψ z‖ ^ 2)
  rw [← c1, ← y1]
  nlinarith [mul_nonneg (mul_nonneg hA c2) (mul_nonneg hB y2), sq_nonneg (A * c), sq_nonneg (B * y)]

theorem norm_le_Pm {v : E3} (hv : ‖v‖ = 1) (y : E3) (hy : 0 ≤ (inner ℝ v y : ℝ)) :
    ‖y‖ ≤ inner ℝ v y + ‖Pm v y‖ := by
  have : y = (inner ℝ v y : ℝ) • v + Pm v y := by rw [Pm]; abel
  calc ‖y‖ = ‖(inner ℝ v y : ℝ) • v + Pm v y‖ := by rw [← this]
    _ ≤ ‖(inner ℝ v y : ℝ) • v‖ + ‖Pm v y‖ := norm_add_le _ _
    _ = _ := by rw [norm_smul, hv, Real.norm_of_nonneg hy, mul_one]

theorem test_smul {Ω : Set E3} {Ψ : E3 → E3} (h : IsTest Ω Ψ) {f : E3 → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) : IsTest Ω (fun z => f z • Ψ z) :=
  ⟨hf.smul h.1, HasCompactSupport.smul_left (f := f) (f' := Ψ) h.2.1, (tsupport_smul_subset_right f Ψ).trans h.2.2⟩

/-- Cone contraction stays inside. -/
theorem cone_in {Ω : Set E3} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) {a : E3} (ha : a ∈ closure Ω)
    {s : ℝ} (hs : 1 ≤ s) {u : E3} (h : Am a 0 s u ∈ Ω) : u ∈ Ω := by
  have hs0 : 0 < s := by linarith
  have := hconv.combo_closure_interior_mem_interior ha (by rwa [hΩ.interior_eq] : _ ∈ interior Ω)
    (sub_nonneg.2 (inv_le_one_of_one_le₀ hs) : (0 : ℝ) ≤ 1 - s⁻¹) (inv_pos.2 hs0) (by ring)
  rw [hΩ.interior_eq] at this
  convert this using 1
  simp only [Am, Mm, smul_zero, add_zero, smul_add, smul_smul, inv_mul_cancel₀ hs0.ne', one_smul]
  module

/-- The contraction towards a line stays inside. -/
theorem line_in {Ω : Set E3} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) {a v : E3} (hv : ‖v‖ = 1)
    {s : ℝ} (hs : 1 ≤ s) {u : E3} (h : Am a v s u ∈ Ω)
    (ha : a + (inner ℝ v (Am a v s u - a) : ℝ) • v ∈ closure Ω) : u ∈ Ω := by
  have hs0 : 0 < s := by linarith
  have := hconv.combo_closure_interior_mem_interior ha (by rwa [hΩ.interior_eq] : _ ∈ interior Ω)
    (sub_nonneg.2 (inv_le_one_of_one_le₀ hs) : (0 : ℝ) ≤ 1 - s⁻¹) (inv_pos.2 hs0) (by ring)
  rw [hΩ.interior_eq] at this
  convert this using 1
  have e1 : Am a v s u - a = Mm v s (u - a) := by simp [Am]
  rw [e1, inner_Mm (Or.inr hv)]
  simp only [Am, Mm, smul_add, smul_smul, mul_sub, sub_mul, one_mul, inv_mul_cancel₀ hs0.ne', one_smul]
  have e2 : s⁻¹ * (s * (inner ℝ v (u - a) : ℝ)) = inner ℝ v (u - a) := by field_simp
  match_scalars <;> field_simp <;> ring

theorem tip_arith {x χx d L w h ε nz P cu ps : ℝ} (g1 : 0 ≤ x) (g2 : P ≤ w) (g3 : nz ≤ x + P)
    (q1 : 0 ≤ χx ∧ χx ≤ 1) (q2 : L ≤ x → χx = 1) (q3 : |x| * |d| ≤ ε) (q4 : h * |d| ≤ ε)
    (hL : 0 ≤ L) (hw : 0 ≤ w) (hwh : w ≤ h) (hnz : 0 ≤ nz) (hcu : 0 ≤ cu) (hps : 0 ≤ ps) :
    nz * (|1 - χx| * cu + |d| * ps) ≤ (L + w) * cu + 2 * ε * ps := by
  have hd := abs_nonneg d
  rw [abs_of_nonneg g1] at q3
  have h1 : nz * |1 - χx| ≤ L + w := by
    rw [abs_of_nonneg (by linarith [q1.2])]
    by_cases hxL : L ≤ x
    · rw [q2 hxL]; linarith
    · have : nz ≤ L + w := by linarith [not_le.1 hxL]
      nlinarith [q1.1, q1.2]
  have h2 : nz * |d| ≤ 2 * ε := by
    have : nz ≤ x + h := by linarith
    nlinarith
  calc nz * (|1 - χx| * cu + |d| * ps) = (nz * |1 - χx|) * cu + (nz * |d|) * ps := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right h1 hcu) (mul_le_mul_of_nonneg_right h2 hps)

set_option maxHeartbeats 1000000 in
/-- The part of the test field near one end of the domain. -/
theorem tip {Ω : Set E3} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) (hb : Bornology.IsBounded Ω) {E : E3 → E3}
    (hE : MemLp E 2 (volume.restrict Ω)) (hdiv : IsDivFree Ω E) {p v : E3} (hv : ‖v‖ = 1)
    (hp : p ∈ closure Ω) {w : ℝ} (hw : 0 ≤ w)
    (hgeo : ∀ z ∈ Ω, 0 ≤ (inner ℝ v (z - p) : ℝ) ∧ ‖Pm v (z - p)‖ ≤ w)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ1 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1) {L h ε : ℝ} (hL : 0 ≤ L)
    (hwh : w ≤ h) (hε : 0 ≤ ε)
    (hχL : ∀ x, L ≤ x → χ x = 1) (hχa : ∀ x, |x| * |deriv χ x| ≤ ε) (hχb : ∀ x, h * |deriv χ x| ≤ ε)
    {Ψ : E3 → E3} (hΨ : IsTest Ω Ψ) :
    |∫ u in Ω, (inner ℝ (E u) ((1 - χ (inner ℝ v (u - p))) • Ψ u) : ℝ)| ≤
      4 * ((L + w) * √(∫ z, ‖curl Ψ z‖ ^ 2) + 2 * ε * √(∫ z, ‖Ψ z‖ ^ 2)) * √(∫ u in Ω, ‖E u‖ ^ 2) := by
  set f : E3 → ℝ := fun z => 1 - χ (inner ℝ v (z - p)) with hf
  have hfs : ContDiff ℝ (⊤ : ℕ∞) f := contDiff_const.sub
    (hχ.comp (contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)))
  have hT := test_smul hΨ hfs
  have hfd : ∀ z, HasFDerivAt f ((-deriv χ (inner ℝ v (z - p))) • innerSL ℝ v) z := by
    intro z
    have i1 : HasFDerivAt (fun y : E3 => (inner ℝ v (y - p) : ℝ)) (innerSL ℝ v) z :=
      (innerSL ℝ v).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const p)
    have i2 : HasDerivAt (fun t => 1 - χ t) (-deriv χ (inner ℝ v (z - p))) (inner ℝ v (z - p)) :=
      ((hχ.differentiable (by simp)) _).hasDerivAt.const_sub 1
    exact HasDerivAt.comp_hasFDerivAt (h₂ := fun t : ℝ => 1 - χ t) z i2 i1
  have hLw : 0 ≤ L + w := add_nonneg hL hw
  have h2ε : 0 ≤ 2 * ε := by linarith
  have hN0 : 0 ≤ 2 * ((L + w) * √(∫ z, ‖curl Ψ z‖ ^ 2) + 2 * ε * √(∫ z, ‖Ψ z‖ ^ 2)) :=
    mul_nonneg zero_le_two (add_nonneg (mul_nonneg hLw (Real.sqrt_nonneg _))
      (mul_nonneg h2ε (Real.sqrt_nonneg _)))
  have key := hom_cone hΩ hb hE hdiv hT.1 hT.2.1
    (fun s hs u hu => cone_in hΩ hconv hp hs (hT.2.2 hu)) hN0
    (N_bound hΨ.1 hΨ.2.1 (fun z => ‖z - p‖) hLw h2ε (fun z => norm_nonneg _) ?_)
  · refine key.trans (le_of_eq (by ring))
  · intro z
    by_cases hz : z ∈ tsupport Ψ
    · have hzΩ := hΨ.2.2 hz
      obtain ⟨g1, g2⟩ := hgeo z hzΩ
      have g3 := norm_le_Pm hv (z - p) g1
      have g4 := curl_mul_le hv (hfd z) ((hΨ.1.differentiable (by simp)) z)
      have g7 : f z = 1 - χ (inner ℝ v (z - p)) := rfl
      have q1 := hχ1 (inner ℝ v (z - p))
      have q2 := hχL (inner ℝ v (z - p))
      have q3 := hχa (inner ℝ v (z - p))
      have q4 := hχb (inner ℝ v (z - p))
      have g8 : ‖z - p‖ * ‖curl (fun y => f y • Ψ y) z‖ ≤
          ‖z - p‖ * (|f z| * ‖curl Ψ z‖ + |-deriv χ (inner ℝ v (z - p))| * ‖Ψ z‖) :=
        mul_le_mul_of_nonneg_left g4 (norm_nonneg _)
      refine g8.trans ?_
      rw [abs_neg, g7]
      exact tip_arith g1 g2 g3 q1 q2 q3 q4 hL hw hwh (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
    · have : z ∉ tsupport (fun y => f y • Ψ y) := fun h => hz (tsupport_smul_subset_right f Ψ h)
      rw [curl_zero this, norm_zero, mul_zero]
      exact add_nonneg (mul_nonneg hLw (norm_nonneg _)) (mul_nonneg h2ε (norm_nonneg _))

theorem mid_arith {P fa da cu ps w ε h : ℝ} (hP0 : 0 ≤ P) (hP : P ≤ 2 * w) (hf : fa ≤ 1) (hf0 : 0 ≤ fa)
    (hd : da ≤ 2 * (ε / h)) (hd0 : 0 ≤ da) (hcu : 0 ≤ cu) (hps : 0 ≤ ps) :
    P * (fa * cu + da * ps) ≤ 2 * w * cu + 2 * w * (2 * (ε / h)) * ps := by
  have h1 : P * fa ≤ 2 * w * 1 := mul_le_mul hP hf hf0 (hP0.trans hP)
  have h2 : P * da ≤ 2 * w * (2 * (ε / h)) := mul_le_mul hP hd hd0 (hP0.trans hP)
  calc P * (fa * cu + da * ps) = (P * fa) * cu + (P * da) * ps := by ring
    _ ≤ (2 * w * 1) * cu + (2 * w * (2 * (ε / h))) * ps :=
      add_le_add (mul_le_mul_of_nonneg_right h1 hcu) (mul_le_mul_of_nonneg_right h2 hps)
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- The part of the test field away from both ends of the domain. -/
theorem middle {Ω : Set E3} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) (hb : Bornology.IsBounded Ω) {E : E3 → E3}
    (hE : MemLp E 2 (volume.restrict Ω)) (hdiv : IsDivFree Ω E) {p v a : E3} (hv : ‖v‖ = 1)
    {w ℓ h ε : ℝ} (hw : 0 ≤ w) (hh : 0 < h) (hε : 0 ≤ ε)
    (hgeo : ∀ z ∈ Ω, 0 ≤ (inner ℝ v (z - p) : ℝ) ∧ (inner ℝ v (z - p) : ℝ) ≤ ℓ)
    (hPa : ∀ z ∈ Ω, ‖Pm v (z - a)‖ ≤ 2 * w)
    {χ : ℝ → ℝ} (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ1 : ∀ x, 0 ≤ χ x ∧ χ x ≤ 1)
    (hχ0 : ∀ x, 0 ≤ x → x ≤ h → χ x = 0)
    (hχL : ∀ x, ℓ - h ≤ x → χ x = 1) (hχb : ∀ x, h * |deriv χ x| ≤ ε)
    (hva : (inner ℝ v (a - p) : ℝ) = 0)
    (hax : ∀ x, h ≤ x → x ≤ ℓ - h → a + x • v ∈ closure Ω) {S : ℝ} (hS : 1 ≤ S)
    {Ψ : E3 → E3} (hΨ : IsTest Ω Ψ) :
    |∫ u in Ω, (inner ℝ (E u) ((χ (inner ℝ v (u - p)) + χ (ℓ - inner ℝ v (u - p)) - 1) • Ψ u) : ℝ)| ≤
      √(∫ u in Ω ∩ {u | Am a v S u ∈ Ω}, ‖E u‖ ^ 2) * √(∫ z, ‖Ψ z‖ ^ 2) +
      4 * w * (√(∫ z, ‖curl Ψ z‖ ^ 2) + 2 * (ε / h) * √(∫ z, ‖Ψ z‖ ^ 2)) * Real.log S *
        √(∫ u in Ω, ‖E u‖ ^ 2) := by
  set f : E3 → ℝ := fun z => χ (inner ℝ v (z - p)) + χ (ℓ - inner ℝ v (z - p)) - 1 with hf
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun z : E3 => (inner ℝ v (z - p) : ℝ)) :=
    contDiff_const.inner ℝ (contDiff_id.sub contDiff_const)
  have hfs : ContDiff ℝ (⊤ : ℕ∞) f :=
    ((hχ.comp hlin).add (hχ.comp (contDiff_const.sub hlin))).sub contDiff_const
  have hT := test_smul hΨ hfs
  have hfd : ∀ z, HasFDerivAt f ((deriv χ (inner ℝ v (z - p)) - deriv χ (ℓ - inner ℝ v (z - p))) •
      innerSL ℝ v) z := by
    intro z
    have i1 : HasFDerivAt (fun y : E3 => (inner ℝ v (y - p) : ℝ)) (innerSL ℝ v) z :=
      (innerSL ℝ v).hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const p)
    have i2 : HasDerivAt (fun t => χ t + χ (ℓ - t) - 1)
        (deriv χ (inner ℝ v (z - p)) - deriv χ (ℓ - inner ℝ v (z - p))) (inner ℝ v (z - p)) := by
      have j1 := ((hχ.differentiable (by simp)) (inner ℝ v (z - p))).hasDerivAt
      have j2 := ((hχ.differentiable (by simp)) (ℓ - inner ℝ v (z - p))).hasDerivAt.comp_const_sub ℓ
        (inner ℝ v (z - p))
      exact ((j1.add j2).sub_const 1).congr_deriv (by ring)
    exact HasDerivAt.comp_hasFDerivAt (h₂ := fun t : ℝ => χ t + χ (ℓ - t) - 1) z i2 i1
  have hf1 : ∀ z, |f z| ≤ 1 := by
    intro z
    have q1 := hχ1 (inner ℝ v (z - p))
    have q2 := hχ1 (ℓ - inner ℝ v (z - p))
    have : f z = χ (inner ℝ v (z - p)) + χ (ℓ - inner ℝ v (z - p)) - 1 := rfl
    rw [this, abs_le]
    constructor <;> linarith [q1.1, q1.2, q2.1, q2.2]
  have hzero : ∀ z, z ∉ tsupport Ψ → Ψ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport hz
  have hsupp : tsupport (fun y => f y • Ψ y) ⊆ {z | h ≤ (inner ℝ v (z - p) : ℝ) ∧ (inner ℝ v (z - p) : ℝ) ≤ ℓ - h} := by
    apply closure_minimal
    · intro z hz
      have hz1 : z ∈ tsupport Ψ := by
        by_contra hcon
        exact hz (by simp only [hzero z hcon, smul_zero])
      obtain ⟨g1, g2⟩ := hgeo z (hΨ.2.2 hz1)
      have hz2 : f z ≠ 0 := fun h0 => hz (by simp only [h0, zero_smul])
      have hz3 : f z = χ (inner ℝ v (z - p)) + χ (ℓ - inner ℝ v (z - p)) - 1 := rfl
      constructor
      · by_contra hcon
        have hcon := not_le.1 hcon
        apply hz2
        rw [hz3, hχ0 _ g1 hcon.le, hχL _ (by linarith)]; ring
      · by_contra hcon
        have hcon := not_le.1 hcon
        apply hz2
        rw [hz3, hχL _ hcon.le, hχ0 (ℓ - inner ℝ v (z - p)) (by linarith) (by linarith)]; ring
    · exact (isClosed_le continuous_const hlin.continuous).inter (isClosed_le hlin.continuous continuous_const)
  have hw2 : 0 ≤ 2 * w := by linarith
  have hεh : 0 ≤ 2 * (ε / h) := by have := div_nonneg hε hh.le; linarith
  have hB0 : 0 ≤ 2 * w * (2 * (ε / h)) := mul_nonneg hw2 hεh
  have hN0 : 0 ≤ 2 * (2 * w * √(∫ z, ‖curl Ψ z‖ ^ 2) + 2 * w * (2 * (ε / h)) * √(∫ z, ‖Ψ z‖ ^ 2)) :=
    mul_nonneg zero_le_two (add_nonneg (mul_nonneg hw2 (Real.sqrt_nonneg _))
      (mul_nonneg hB0 (Real.sqrt_nonneg _)))
  have key := hom_line hΩ hb hE hdiv (a := a) hv hT.1 hT.2.1 hS
    (fun s hs u hu => by
      obtain ⟨b1, b2⟩ := hsupp hu
      have e1 : (inner ℝ v (Am a v s u - a) : ℝ) = inner ℝ v (Am a v s u - p) := by
        have : Am a v s u - p = (Am a v s u - a) + (a - p) := by abel
        rw [this, inner_add_right, hva, add_zero]
      exact line_in hΩ hconv hv hs (hT.2.2 hu) (by rw [e1]; exact hax _ b1 b2)) hN0
    (N_bound hΨ.1 hΨ.2.1 (fun z => ‖Pm v (z - a)‖) hw2 hB0 (fun z => norm_nonneg _) ?_)
  · refine key.trans ?_
    have m1 : √(∫ u in Ω ∩ {u | Am a v S u ∈ tsupport (fun y => f y • Ψ y)}, ‖E u‖ ^ 2) ≤
        √(∫ u in Ω ∩ {u | Am a v S u ∈ Ω}, ‖E u‖ ^ 2) := by
      apply Real.sqrt_le_sqrt
      refine setIntegral_mono_set (((memLp_two_iff_integrable_sq_norm hE.1).1 hE).mono_measure
        (Measure.restrict_mono inter_subset_left le_rfl)) (Eventually.of_forall fun u => sq_nonneg _)
        (Eventually.of_forall fun u hu => ⟨hu.1, hT.2.2 hu.2⟩)
    have m2 : √(∫ z, ‖f z • Ψ z‖ ^ 2) ≤ √(∫ z, ‖Ψ z‖ ^ 2) := by
      apply Real.sqrt_le_sqrt
      refine integral_mono (sq_int hT.1.continuous hT.2.1) (sq_int hΨ.1.continuous hΨ.2.1) fun z => ?_
      simp only
      rw [norm_smul, Real.norm_eq_abs]
      refine pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) (norm_nonneg _)) ?_ 2
      exact mul_le_of_le_one_left (norm_nonneg _) (hf1 z)
    refine add_le_add (mul_le_mul m1 m2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) (le_of_eq ?_)
    ring
  · intro z
    by_cases hz : z ∈ tsupport Ψ
    · have hzΩ := hΨ.2.2 hz
      have g4 := curl_mul_le hv (hfd z) ((hΨ.1.differentiable (by simp)) z)
      have g8 := mul_le_mul_of_nonneg_left g4 (norm_nonneg (Pm v (z - a)))
      refine g8.trans ?_
      refine mid_arith (norm_nonneg _) (hPa z hzΩ) (hf1 z) (abs_nonneg _) ?_ (abs_nonneg _)
        (norm_nonneg _) (norm_nonneg _)
      have b1 : |deriv χ (inner ℝ v (z - p))| ≤ ε / h := by
        rw [le_div_iff₀ hh, mul_comm]; exact hχb _
      have b2 : |deriv χ (ℓ - inner ℝ v (z - p))| ≤ ε / h := by
        rw [le_div_iff₀ hh, mul_comm]; exact hχb _
      have b3 := abs_sub (deriv χ (inner ℝ v (z - p))) (deriv χ (ℓ - inner ℝ v (z - p)))
      linarith
    · have : z ∉ tsupport (fun y => f y • Ψ y) := fun h => hz (tsupport_smul_subset_right f Ψ h)
      rw [curl_zero this, norm_zero, mul_zero]
      exact add_nonneg (mul_nonneg hw2 (norm_nonneg _)) (mul_nonneg hB0 (norm_nonneg _))

theorem Pm_neg (v y : E3) : Pm (-v) y = Pm v y := by
  simp only [Pm, inner_neg_left]; module

theorem Pm_add (v x y : E3) : Pm v (x + y) = Pm v x + Pm v y := by
  simp only [Pm, inner_add_right]; module

theorem Pm_smul_self {v : E3} (hv : ‖v‖ = 1) (t : ℝ) : Pm v (t • v) = 0 := by
  rw [Pm, inner_smul_right, real_inner_self_eq_norm_sq, hv]; module

theorem tri_in {Ω : Set E3} (hconv : Convex ℝ Ω) {p v n : E3} {ℓ w xm : ℝ} (hℓ : 0 < ℓ)
    (hx0 : 0 ≤ xm) (hx1 : xm ≤ ℓ) (hp : p ∈ closure Ω) (hq : p + ℓ • v ∈ closure Ω)
    (hm : p + xm • v + w • n ∈ closure Ω) {α x : ℝ} (hα : 0 ≤ α) (h1 : α * ℓ ≤ x)
    (h2 : x ≤ ℓ - α * ℓ) : p + (α * w) • n + x • v ∈ closure Ω := by
  have hβ : α * xm ≤ x := (mul_le_mul_of_nonneg_left hx1 hα).trans h1
  have hx2 : 0 ≤ α * xm := mul_nonneg hα hx0
  have hb : 0 ≤ (x - α * xm) / ℓ := div_nonneg (by linarith) hℓ.le
  have hb2 : (x - α * xm) / ℓ ≤ 1 - α := by
    rw [div_le_iff₀ hℓ]; linarith
  have := conv3 hconv.closure hp hq hm (a := 1 - α - (x - α * xm) / ℓ) (b := (x - α * xm) / ℓ) (c := α)
    (by linarith) hb hα (by ring)
  convert this using 1
  have e : x = (x - α * xm) / ℓ * ℓ + α * xm := by field_simp; ring
  have e2 : x • v = ((x - α * xm) / ℓ * ℓ) • v + (α * xm) • v := by rw [← add_smul, ← e]
  rw [e2]
  module

theorem needle_arith {e y c w k ε S lk T1 T2 T3 I r : ℝ} (he : 0 ≤ e) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (hw : 0 < w) (hk : 2 ≤ k) (hε : 0 ≤ ε) (hlk : 0 < lk) (hlk1 : lk ≤ k) (hS0 : 0 ≤ S) (hS : S ≤ 6 * lk)
    (hε1 : 512 * ε ≤ 1) (hεlk : 512 * (ε * lk) ≤ lk) (hεk : 512 * (ε * lk) ≤ k)
    (h1 : |T1| ≤ 4 * ((k * (k * w) + w) * c + 2 * ε * y) * e)
    (h2 : |T2| ≤ 4 * ((k * (k * w) + w) * c + 2 * ε * y) * e)
    (hr : r ≤ 3 / 4 * e)
    (h3 : |T3| ≤ r * y + 4 * w * (c + 2 * (ε / (k * w)) * y) * S * e)
    (hI : I = T1 + T2 + T3) : |I| ≤ e * (7 / 8 * y + 40 * (k ^ 2 * w) * c) := by
  have hk0 : 0 < k := by linarith
  have hkk : k ≤ k ^ 2 := by nlinarith
  have hk1 : 1 ≤ k ^ 2 := by nlinarith
  have a1 : |I| ≤ |T1| + |T2| + |T3| := by
    rw [hI]; exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  have a2 : 4 * w * (c + 2 * (ε / (k * w)) * y) * S * e =
      (4 * w * c * S + 8 * (ε * S / k) * y) * e := by field_simp; ring
  have a3 : ε * S / k ≤ 6 / 512 := by
    rw [div_le_iff₀ hk0]
    have := mul_le_mul_of_nonneg_left hS hε
    linarith
  have a4 : w * c * S ≤ w * c * (6 * k ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hw.le hc)
  have a5 : (k * (k * w) + w) * c ≤ 2 * (k ^ 2 * w) * c := by
    apply mul_le_mul_of_nonneg_right _ hc
    nlinarith
  have a6 : 2 * ε * y ≤ 2 / 512 * y := mul_le_mul_of_nonneg_right (by linarith) hy
  have a7 : (ε * S / k) * y ≤ 6 / 512 * y := mul_le_mul_of_nonneg_right a3 hy
  have a8 : r * y ≤ 3 / 4 * e * y := mul_le_mul_of_nonneg_right hr hy
  rw [a2] at h3
  have a9 : 4 * ((k * (k * w) + w) * c + 2 * ε * y) * e ≤ 4 * (2 * (k ^ 2 * w) * c + 2 / 512 * y) * e :=
    mul_le_mul_of_nonneg_right (by linarith) he
  have a10 : (4 * w * c * S + 8 * (ε * S / k) * y) * e ≤ (24 * (k ^ 2 * w) * c + 48 / 512 * y) * e :=
    mul_le_mul_of_nonneg_right (by linarith) he
  have a11 : 0 ≤ e * y := mul_nonneg he hy
  calc |I| ≤ 2 * (4 * (2 * (k ^ 2 * w) * c + 2 / 512 * y) * e) + (3 / 4 * e * y +
        (24 * (k ^ 2 * w) * c + 48 / 512 * y) * e) := by linarith
    _ = e * (40 * (k ^ 2 * w) * c) + (64 / 512 + 3 / 4 - 1 / 512 * 0) * (e * y) - 0 - (1/512 * 0) := by ring
    _ ≤ _ := by nlinarith

set_option maxHeartbeats 2000000 in
theorem needle {Ω : Set E3} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) (hb : Bornology.IsBounded Ω) {E : E3 → E3}
    (hE : MemLp E 2 (volume.restrict Ω)) (hdiv : IsDivFree Ω E) {p v n : E3} (hv : ‖v‖ = 1) (hn : ‖n‖ = 1)
    (hvn : (inner ℝ v n : ℝ) = 0) {ℓ w xm k C : ℝ} (hw : 0 < w) (hC : 0 < C) (hk : 2 ≤ k)
    (hkC : 512 * C ≤ Real.log k) (hℓ : ℓ = k ^ 4 * w)
    (hx0 : 0 ≤ xm) (hx1 : xm ≤ ℓ) (hp : p ∈ closure Ω) (hq : p + ℓ • v ∈ closure Ω)
    (hm : p + xm • v + w • n ∈ closure Ω)
    (hgeo : ∀ z ∈ closure Ω, 0 ≤ (inner ℝ v (z - p) : ℝ) ∧ (inner ℝ v (z - p) : ℝ) ≤ ℓ ∧
        ‖Pm v (z - p)‖ ≤ w ∧ ‖z - p‖ ≤ ℓ)
    (hcut : ∀ h k : ℝ, 0 < h → 1 < k → ∃ χ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧ (∀ x, 0 ≤ x → x ≤ h → χ x = 0) ∧ (∀ x, k * h ≤ x → χ x = 1) ∧
      (∀ x, |x| * |deriv χ x| ≤ C / Real.log k) ∧ (∀ x, h * |deriv χ x| ≤ C / Real.log k))
    {Ψ : E3 → E3} (hΨ : IsTest Ω Ψ) :
    |∫ u in Ω, (inner ℝ (E u) (Ψ u) : ℝ)| ≤ √(∫ u in Ω, ‖E u‖ ^ 2) *
      (7 / 8 * √(∫ z, ‖Ψ z‖ ^ 2) + 40 * (k ^ 2 * w) * √(∫ z, ‖curl Ψ z‖ ^ 2)) := by
  have hk0 : 0 < k := by linarith
  have hh : 0 < k * w := mul_pos hk0 hw
  obtain ⟨χ, c1, c2, c3, c4, c5, c6⟩ := hcut (k * w) k hh (by linarith)
  have hlk : 0 < Real.log k := Real.log_pos (by linarith)
  set ε := C / Real.log k with hε
  have hε0 : 0 ≤ ε := (div_pos hC hlk).le
  have hεlk : ε * Real.log k = C := by rw [hε]; field_simp
  have hlkk : Real.log k ≤ k := (Real.log_le_sub_one_of_pos hk0).trans (by linarith)
  have hk3 : 8 ≤ k ^ 3 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hk 3
    norm_num at this; exact this
  have hℓ0 : 0 < ℓ := by rw [hℓ]; exact mul_pos (pow_pos hk0 4) hw
  -- `k h ≤ ℓ - h`
  have hLL : k * (k * w) ≤ ℓ - k * w := by
    rw [hℓ]
    have : k * k + k ≤ k ^ 4 := by
      have h2 : k ≤ k * k := by nlinarith
      have h4 : k ^ 4 = (k * k) * (k * k) := by ring
      rw [h4]; nlinarith
    nlinarith
  have hvv : (inner ℝ v v : ℝ) = 1 := by rw [real_inner_self_eq_norm_sq, hv]; norm_num
  have hwh : w ≤ k * w := by nlinarith
  have hg : ∀ z ∈ Ω, _ := fun z hz => hgeo z (subset_closure hz)
  -- first end
  have t1 := tip hΩ hconv hb hE hdiv hv hp hw.le (fun z hz => ⟨(hg z hz).1, (hg z hz).2.2.1⟩) c1 c2
    (L := k * (k * w)) (mul_nonneg hk0.le hh.le) hwh hε0 c4 c5 c6 hΨ
  -- second end
  have hi2 : ∀ z : E3, (inner ℝ (-v) (z - (p + ℓ • v)) : ℝ) = ℓ - inner ℝ v (z - p) := by
    intro z
    have : z - (p + ℓ • v) = (z - p) - ℓ • v := by abel
    rw [this, inner_neg_left, inner_sub_right, inner_smul_right, hvv]; ring
  have hP2 : ∀ z : E3, Pm (-v) (z - (p + ℓ • v)) = Pm v (z - p) := by
    intro z
    have : z - p = (z - (p + ℓ • v)) + ℓ • v := by abel
    rw [Pm_neg, this, Pm_add, Pm_smul_self hv, add_zero]
  have t2 := tip hΩ hconv hb hE hdiv (v := -v) (by rw [norm_neg, hv]) hq hw.le
    (fun z hz => ⟨by rw [hi2]; linarith [(hg z hz).2.1], by rw [hP2]; exact (hg z hz).2.2.1⟩) c1 c2
    (L := k * (k * w)) (mul_nonneg hk0.le hh.le) hwh hε0 c4 c5 c6 hΨ
  simp only [hi2] at t2
  -- the middle part with two different lines
  set S := 5 * k ^ 3 with hSdef
  have hS1 : 1 ≤ S := by rw [hSdef]; linarith
  have hlS : Real.log S ≤ 6 * Real.log k := by
    have h5 : S ≤ k ^ 6 := by
      rw [hSdef]
      have : k ^ 6 = k ^ 3 * k ^ 3 := by ring
      rw [this]; nlinarith
    calc Real.log S ≤ Real.log (k ^ 6) := Real.log_le_log (by linarith) h5
      _ = _ := by rw [Real.log_pow]; norm_num
  have hlS0 : 0 ≤ Real.log S := Real.log_nonneg hS1
  set α := (k ^ 3)⁻¹ with hα
  have hα0 : 0 < α := inv_pos.2 (by linarith)
  have hα1 : α ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hαℓ : α * ℓ = k * w := by rw [hα, hℓ]; field_simp
  have hαS : S * α = 5 := by rw [hSdef, hα]; field_simp
  have hpn : Pm v n = n := by rw [Pm, hvn, zero_smul, sub_zero]
  have hχL : ∀ x, ℓ - k * w ≤ x → χ x = 1 := fun x hx => c4 x (hLL.trans hx)
  have hgg : ∀ z ∈ Ω, 0 ≤ (inner ℝ v (z - p) : ℝ) ∧ (inner ℝ v (z - p) : ℝ) ≤ ℓ :=
    fun z hz => ⟨(hg z hz).1, (hg z hz).2.1⟩
  have hPn : ∀ (z : E3) (t : ℝ), Pm v (z - (p + t • n)) = Pm v (z - p) - t • n := by
    intro z t
    have h5 : z - p = (z - (p + t • n)) + t • n := by abel
    have h6 : Pm v (t • n) = t • n := by
      simp only [Pm, inner_smul_right, hvn, mul_zero, zero_smul, sub_zero]
    rw [h5, Pm_add, h6]; abel
  have hPa : ∀ t : ℝ, 0 ≤ t → t ≤ w → ∀ z ∈ Ω, ‖Pm v (z - (p + t • n))‖ ≤ 2 * w := by
    intro t ht0 ht z hz
    rw [hPn]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, hn, Real.norm_of_nonneg ht0]
    linarith [(hg z hz).2.2.1]
  have hmid : ∀ β : ℝ, 0 ≤ β → β ≤ α → _ := fun β hβ0 hβ => middle hΩ hconv hb hE hdiv (p := p) (v := v)
    (a := p + (β * w) • n) hv hw.le hh hε0 hgg
    (hPa (β * w) (mul_nonneg hβ0 hw.le) (by nlinarith)) c1 c2 c3 hχL c6
    (by rw [add_sub_cancel_left, inner_smul_right, hvn, mul_zero])
    (fun x hx1' hx2' => by
      have h7 : β * ℓ ≤ α * ℓ := mul_le_mul_of_nonneg_right hβ hℓ0.le
      exact tri_in hconv hℓ0 hx0 hx1 hp hq hm hβ0 (by linarith) (by linarith)) hS1 hΨ
  have m1 := hmid 0 le_rfl hα0.le
  have m2 := hmid α hα0.le le_rfl
  have hEi : IntegrableOn (fun u => ‖E u‖ ^ 2) Ω := (memLp_two_iff_integrable_sq_norm hE.1).1 hE
  have hopen : ∀ a : E3, MeasurableSet (Ω ∩ {u | Am a v S u ∈ Ω}) := fun a =>
    hΩ.measurableSet.inter (hΩ.preimage (cont_Am a v continuous_const continuous_id)).measurableSet
  have hdisj : Disjoint (Ω ∩ {u | Am (p + ((0 : ℝ) * w) • n) v S u ∈ Ω}) (Ω ∩ {u | Am (p + (α * w) • n) v S u ∈ Ω}) := by
    rw [Set.disjoint_left]
    rintro u ⟨_, hu1⟩ ⟨_, hu2⟩
    have b1 := hPa (0 * w) (by rw [zero_mul]) (by rw [zero_mul]; exact hw.le) _ hu1
    have b2 := hPa (α * w) (mul_nonneg hα0.le hw.le) (by nlinarith) _ hu2
    have e1 : ∀ a : E3, Pm v (Am a v S u - a) = S • Pm v (u - a) := by
      intro a
      have : Am a v S u - a = Mm v S (u - a) := by simp [Am]
      rw [this, Pm_Mm (Or.inr hv)]
    rw [e1, hPn] at b1 b2
    have e2 : S • (Pm v (u - p) - (0 * w) • n) - S • (Pm v (u - p) - (α * w) • n) = (5 * w) • n := by
      have : 5 * w = S * (α * w) := by rw [← mul_assoc, hαS]
      rw [this]; module
    have b3 := norm_sub_le (S • (Pm v (u - p) - (0 * w) • n)) (S • (Pm v (u - p) - (α * w) • n))
    rw [e2, norm_smul, hn, Real.norm_of_nonneg (by linarith)] at b3
    linarith
  have hsum : (∫ u in Ω ∩ {u | Am (p + ((0 : ℝ) * w) • n) v S u ∈ Ω}, ‖E u‖ ^ 2) +
      (∫ u in Ω ∩ {u | Am (p + (α * w) • n) v S u ∈ Ω}, ‖E u‖ ^ 2) ≤ ∫ u in Ω, ‖E u‖ ^ 2 := by
    rw [← setIntegral_union hdisj (hopen _) (hEi.mono_set inter_subset_left) (hEi.mono_set inter_subset_left)]
    exact setIntegral_mono_set hEi (Eventually.of_forall fun u => sq_nonneg _)
      (Eventually.of_forall (union_subset inter_subset_left inter_subset_left))
  have hlog5 : 512 * (ε * Real.log k) ≤ Real.log k := by rw [hεlk]; exact hkC
  have hε1 : 512 * ε ≤ 1 := by
    have : 512 * ε * Real.log k ≤ 1 * Real.log k := by linarith
    exact le_of_mul_le_mul_right this hlk
  have he2 : 0 ≤ ∫ u in Ω, ‖E u‖ ^ 2 := integral_nonneg fun u => sq_nonneg _
  have hhalf : ∀ J : ℝ, 2 * J ≤ ∫ u in Ω, ‖E u‖ ^ 2 → √J ≤ 3 / 4 * √(∫ u in Ω, ‖E u‖ ^ 2) := by
    intro J hJ
    rw [show (3 / 4 : ℝ) = √((3 / 4) ^ 2) by rw [Real.sqrt_sq (by norm_num)], ← Real.sqrt_mul (by positivity)]
    apply Real.sqrt_le_sqrt
    nlinarith
  -- splitting
  have hlin : Continuous (fun z : E3 => (inner ℝ v (z - p) : ℝ)) :=
    continuous_const.inner (continuous_id.sub continuous_const)
  have hΨc := hΨ.1.continuous
  have k1 : Continuous (fun u => (1 - χ (inner ℝ v (u - p))) • Ψ u) :=
    (continuous_const.sub (c1.continuous.comp hlin)).smul hΨc
  have k2 : Continuous (fun u => (1 - χ (ℓ - inner ℝ v (u - p))) • Ψ u) :=
    (continuous_const.sub (c1.continuous.comp (continuous_const.sub hlin))).smul hΨc
  have k3 : Continuous (fun u => (χ (inner ℝ v (u - p)) + χ (ℓ - inner ℝ v (u - p)) - 1) • Ψ u) :=
    (((c1.continuous.comp hlin).add (c1.continuous.comp (continuous_const.sub hlin))).sub continuous_const).smul hΨc
  have i1 := int_inner hΩ.measurableSet hb hE k1
  have i2 := int_inner hΩ.measurableSet hb hE k2
  have i3 := int_inner hΩ.measurableSet hb hE k3
  have hsplit : ∫ u in Ω, (inner ℝ (E u) (Ψ u) : ℝ) =
      (∫ u in Ω, (inner ℝ (E u) ((1 - χ (inner ℝ v (u - p))) • Ψ u) : ℝ)) +
      (∫ u in Ω, (inner ℝ (E u) ((1 - χ (ℓ - inner ℝ v (u - p))) • Ψ u) : ℝ)) +
      ∫ u in Ω, (inner ℝ (E u) ((χ (inner ℝ v (u - p)) + χ (ℓ - inner ℝ v (u - p)) - 1) • Ψ u) : ℝ) := by
    have i12 : Integrable (fun u => (inner ℝ (E u) ((1 - χ (inner ℝ v (u - p))) • Ψ u) : ℝ) +
      (inner ℝ (E u) ((1 - χ (ℓ - inner ℝ v (u - p))) • Ψ u) : ℝ)) (volume.restrict Ω) := i1.add i2
    rw [← integral_add i1 i2, ← integral_add i12 i3]
    apply integral_congr_ae
    refine Eventually.of_forall fun u => ?_
    simp only [inner_smul_right]
    ring
  rcases le_total (∫ u in Ω ∩ {u | Am (p + ((0 : ℝ) * w) • n) v S u ∈ Ω}, ‖E u‖ ^ 2)
      (∫ u in Ω ∩ {u | Am (p + (α * w) • n) v S u ∈ Ω}, ‖E u‖ ^ 2) with hle | hle
  · exact needle_arith (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hw hk hε0 hlk hlkk
      hlS0 hlS hε1 hlog5 (hlog5.trans hlkk) t1 t2 (hhalf _ (by linarith)) m1 hsplit
  · exact needle_arith (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hw hk hε0 hlk hlkk
      hlS0 hlS hε1 hlog5 (hlog5.trans hlkk) t1 t2 (hhalf _ (by linarith)) m2 hsplit

theorem int_in2 {μ : Measure E3} {f g : E3 → E3} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    Integrable (fun u => (inner ℝ (f u) (g u) : ℝ)) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr ?_
  filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
  rw [h1, h2]

theorem round {Ω : Set E3} (hΩ : IsOpen Ω) (hconv : Convex ℝ Ω) (hb : Bornology.IsBounded Ω) {E : E3 → E3}
    (hE : MemLp E 2 (volume.restrict Ω)) (hdiv : IsDivFree Ω E) {p : E3} {ℓ : ℝ} (hℓ : 0 ≤ ℓ)
    (hp : p ∈ closure Ω) (hgeo : ∀ z ∈ closure Ω, ‖z - p‖ ≤ ℓ) {Ψ : E3 → E3} (hΨ : IsTest Ω Ψ) :
    |∫ u in Ω, (inner ℝ (E u) (Ψ u) : ℝ)| ≤ √(∫ u in Ω, ‖E u‖ ^ 2) *
      (0 * √(∫ z, ‖Ψ z‖ ^ 2) + 4 * ℓ * √(∫ z, ‖curl Ψ z‖ ^ 2)) := by
  have hN0 : 0 ≤ 2 * (ℓ * √(∫ z, ‖curl Ψ z‖ ^ 2) + 0 * √(∫ z, ‖Ψ z‖ ^ 2)) := by
    rw [zero_mul, add_zero]; exact mul_nonneg zero_le_two (mul_nonneg hℓ (Real.sqrt_nonneg _))
  have key := hom_cone hΩ hb hE hdiv hΨ.1 hΨ.2.1
    (fun s hs u hu => cone_in hΩ hconv hp hs (hΨ.2.2 hu)) hN0
    (N_bound hΨ.1 hΨ.2.1 (fun z => ‖z - p‖) hℓ le_rfl (fun z => norm_nonneg _) ?_)
  · exact key.trans (le_of_eq (by ring))
  · intro z
    rw [zero_mul, add_zero]
    by_cases hz : z ∈ tsupport Ψ
    · exact mul_le_mul_of_nonneg_right (hgeo z (subset_closure (hΨ.2.2 hz))) (norm_nonneg _)
    · rw [curl_zero hz, norm_zero, mul_zero, mul_zero]

theorem limit_step {Ω : Set E3} (hΩ : IsOpen Ω) {E C : E3 → E3}
    (hH : IsH0Curl Ω E C) {θ B : ℝ} (hθ0 : 0 ≤ θ) (hθ : θ ≤ 7 / 8) (hB : 0 ≤ B)
    (h : ∀ Ψ, IsTest Ω Ψ → |∫ u in Ω, (inner ℝ (E u) (Ψ u) : ℝ)| ≤ √(∫ u in Ω, ‖E u‖ ^ 2) *
      (θ * √(∫ z, ‖Ψ z‖ ^ 2) + B * √(∫ z, ‖curl Ψ z‖ ^ 2))) :
    ∫ u in Ω, ‖E u‖ ^ 2 ≤ 64 * B ^ 2 * ∫ u in Ω, ‖C u‖ ^ 2 := by
  obtain ⟨Ψ, hΨ, h1, h2⟩ := hH.approx
  have hE2 : 0 ≤ ∫ u in Ω, ‖E u‖ ^ 2 := integral_nonneg fun u => sq_nonneg _
  have hC2 : 0 ≤ ∫ u in Ω, ‖C u‖ ^ 2 := integral_nonneg fun u => sq_nonneg _
  set e := √(∫ u in Ω, ‖E u‖ ^ 2) with he
  set c := √(∫ u in Ω, ‖C u‖ ^ 2) with hc
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have hc0 : 0 ≤ c := Real.sqrt_nonneg _
  have hee : e ^ 2 = ∫ u in Ω, ‖E u‖ ^ 2 := Real.sq_sqrt hE2
  have hcc : c ^ 2 = ∫ u in Ω, ‖C u‖ ^ 2 := Real.sq_sqrt hC2
  have hΨL : ∀ n, MemLp (Ψ n) 2 (volume.restrict Ω) := fun n =>
    ((memLp_two_iff_integrable_sq_norm (hΨ n).1.continuous.aestronglyMeasurable).2
      (sq_int (hΨ n).1.continuous (hΨ n).2.1).restrict)
  have hcL : ∀ n, MemLp (curl (Ψ n)) 2 (volume.restrict Ω) := fun n =>
    ((memLp_two_iff_integrable_sq_norm (contDiff_curl (hΨ n).1).aestronglyMeasurable).2
      (curl_cont_int (hΨ n).1 (hΨ n).2.1).restrict)
  have r1 : ∀ n, ∫ z, ‖Ψ n z‖ ^ 2 = ∫ z in Ω, ‖Ψ n z‖ ^ 2 := by
    intro n
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
    rw [image_eq_zero_of_notMem_tsupport fun hcon => hz ((hΨ n).2.2 hcon)]; simp
  have r2 : ∀ n, ∫ z, ‖curl (Ψ n) z‖ ^ 2 = ∫ z in Ω, ‖curl (Ψ n) z‖ ^ 2 := by
    intro n
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
    rw [curl_zero fun hcon => hz ((hΨ n).2.2 hcon)]; simp
  have hn : ∀ n, e ^ 2 ≤ e * (θ * (e + √(∫ x in Ω, ‖Ψ n x - E x‖ ^ 2)) +
      B * (c + √(∫ x in Ω, ‖curl (Ψ n) x - C x‖ ^ 2))) + e * √(∫ x in Ω, ‖Ψ n x - E x‖ ^ 2) := by
    intro n
    have a1 := h (Ψ n) (hΨ n)
    rw [r1, r2] at a1
    have a2 := tri hH.memE (hΨL n)
    have a3 := tri hH.memC (hcL n)
    have a4 := cs hH.memE ((hΨL n).sub hH.memE)
    simp only [Pi.sub_apply] at a4
    have i1 := int_in2 hH.memE (hΨL n)
    have i2 := int_in2 hH.memE ((hΨL n).sub hH.memE)
    simp only [Pi.sub_apply] at i2
    have a5 : e ^ 2 = (∫ u in Ω, (inner ℝ (E u) (Ψ n u) : ℝ)) - ∫ u in Ω, (inner ℝ (E u) (Ψ n u - E u) : ℝ) := by
      rw [hee, ← integral_sub i1 i2]
      apply integral_congr_ae
      refine Eventually.of_forall fun u => ?_
      simp only [inner_sub_right]
      rw [real_inner_self_eq_norm_sq]; ring
    have a6 : e * (θ * √(∫ x in Ω, ‖Ψ n x‖ ^ 2) + B * √(∫ x in Ω, ‖curl (Ψ n) x‖ ^ 2)) ≤
        e * (θ * (e + √(∫ x in Ω, ‖Ψ n x - E x‖ ^ 2)) + B * (c + √(∫ x in Ω, ‖curl (Ψ n) x - C x‖ ^ 2))) :=
      mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left a2 hθ0)
        (mul_le_mul_of_nonneg_left a3 hB)) he0
    have a7 := le_abs_self (∫ u in Ω, (inner ℝ (E u) (Ψ n u) : ℝ))
    have a8 := neg_abs_le (∫ u in Ω, (inner ℝ (E u) (Ψ n u - E u) : ℝ))
    linarith
  have s1 : Tendsto (fun n => √(∫ x in Ω, ‖Ψ n x - E x‖ ^ 2)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h1
    rwa [Real.sqrt_zero] at this
  have s2 : Tendsto (fun n => √(∫ x in Ω, ‖curl (Ψ n) x - C x‖ ^ 2)) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp h2
    rwa [Real.sqrt_zero] at this
  have s3 := (((((s1.const_add e).const_mul θ).add ((s2.const_add c).const_mul B)).const_mul e).add
    (s1.const_mul e))
  have s4 := ge_of_tendsto' s3 hn
  rw [add_zero, add_zero, mul_zero, add_zero] at s4
  have s5 : e ≤ 8 * B * c := by
    rcases he0.eq_or_lt with h0 | hpos
    · rw [← h0]; exact mul_nonneg (mul_nonneg (by norm_num) hB) hc0
    · have t1 : e * e ≤ e * (θ * e + B * c) := by rw [← sq]; exact s4
      have t2 := le_of_mul_le_mul_left t1 hpos
      have t3 := mul_le_mul_of_nonneg_right hθ he0
      linarith
  rw [← hee, ← hcc]
  calc e ^ 2 ≤ (8 * B * c) ^ 2 := pow_le_pow_left₀ he0 s5 2
    _ = _ := by ring

theorem key_ineq : ∃ K : ℝ, 0 < K ∧ ∀ Ω ∈ convexShapes, ∃ A : ℝ, 0 < A ∧
    ENNReal.ofReal (A / 64) ≤ perimeter Ω ∧ ∀ E C, IsH0Curl Ω E C → IsDivFree Ω E →
      ∫ u in Ω, ‖E u‖ ^ 2 ≤ K * A * ∫ u in Ω, ‖C u‖ ^ 2 := by
  obtain ⟨C0, hC0, hcut⟩ := cutoff
  set k0 := max 2 (Real.exp (512 * C0)) with hk0
  have hk02 : 2 ≤ k0 := le_max_left _ _
  have hk0p : 0 < k0 := by linarith
  refine ⟨1024 * k0 ^ 4 + 102400, by positivity, ?_⟩
  rintro Ω ⟨hne, hb, hΩ, hconv⟩
  obtain ⟨p, v, n, ℓ, w, x, hv, hn, hvn, hw, hwℓ, hx0, hx1, hp, hq, hm, hgeo⟩ := geo hΩ hb hne
  have hℓ : 0 < ℓ := hw.trans_le hwℓ
  refine ⟨ℓ * w, mul_pos hℓ hw, per_lower hΩ hconv hb hne hv hn hvn hℓ hw hp hq hm, ?_⟩
  intro E C hH hdiv
  have hC2 : 0 ≤ ∫ u in Ω, ‖C u‖ ^ 2 := integral_nonneg fun u => sq_nonneg _
  set k := √(√(ℓ / w)) with hk
  have hkp : 0 ≤ k := Real.sqrt_nonneg _
  have hk4 : ℓ = k ^ 4 * w := by
    have h1 : k ^ 4 = ℓ / w := by
      have : k ^ 4 = (k ^ 2) ^ 2 := by ring
      rw [this, hk, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (div_nonneg hℓ.le hw.le)]
    rw [h1]; field_simp
  by_cases hcase : k ≤ k0
  · have h1 := limit_step hΩ hH le_rfl (by norm_num) (by linarith : 0 ≤ 4 * ℓ)
      (fun Ψ hΨ => round hΩ hconv hb hH.memE hdiv hℓ.le hp (fun z hz => (hgeo z hz).2.2.2) hΨ)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hC2)
    have h2 : k ^ 4 ≤ k0 ^ 4 := pow_le_pow_left₀ hkp hcase 4
    have h3 : ℓ * ℓ ≤ k0 ^ 4 * (ℓ * w) := by
      calc ℓ * ℓ = k ^ 4 * (ℓ * w) := by nth_rewrite 2 [hk4]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h2 (mul_nonneg hℓ.le hw.le)
    have h4 : 0 ≤ ℓ * w := mul_nonneg hℓ.le hw.le
    nlinarith
  · have hcase := not_le.1 hcase
    have hk2 : 2 ≤ k := hk02.trans hcase.le
    have hlog : 512 * C0 ≤ Real.log k := by
      rw [Real.le_log_iff_exp_le (by linarith)]
      exact (le_max_right _ _).trans hcase.le
    have h1 := limit_step hΩ hH (by norm_num) le_rfl
      (mul_nonneg (by norm_num) (mul_nonneg (sq_nonneg k) hw.le) : 0 ≤ 40 * (k ^ 2 * w))
      (fun Ψ hΨ => needle hΩ hconv hb hH.memE hdiv hv hn hvn hw hC0 hk2 hlog hk4 hx0 hx1 hp hq hm hgeo hcut hΨ)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ hC2)
    have h3 : 64 * (40 * (k ^ 2 * w)) ^ 2 = 102400 * (ℓ * w) := by rw [hk4]; ring
    rw [h3]
    have h4 : 0 ≤ ℓ * w := mul_nonneg hℓ.le hw.le
    have h5 : 0 ≤ k0 ^ 4 := by positivity
    nlinarith [mul_nonneg h5 h4]

theorem final : 0 < mStar := by
  obtain ⟨K, hK, h⟩ := key_ineq
  have hc : 0 < 1 / (64 * K) := by positivity
  refine lt_of_lt_of_le (ENNReal.ofReal_pos.2 hc) ?_
  unfold mStar
  refine le_iInf₂ fun Ω hΩ => ?_
  obtain ⟨A, hA, hper, hE⟩ := h Ω hΩ
  have hlam : ENNReal.ofReal (1 / (K * A)) ≤ lambdaMax Ω := by
    unfold lambdaMax
    refine le_iInf fun E => le_iInf fun C => le_iInf fun hH => le_iInf fun hd => le_iInf fun hpos => ?_
    apply ENNReal.ofReal_le_ofReal
    rw [div_le_div_iff₀ (by positivity) hpos, one_mul]
    have := hE E C hH hd
    linarith
  calc ENNReal.ofReal (1 / (64 * K)) = ENNReal.ofReal (A / 64) * ENNReal.ofReal (1 / (K * A)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
    _ ≤ _ := mul_le_mul' hper hlam

end MX

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_21794_c2.main := MX.final
