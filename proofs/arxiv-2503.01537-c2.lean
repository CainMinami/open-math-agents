import OMAStatements.S_arxiv_2503_01537_c2
import Mathlib

/-!
Proof of arxiv-2503.01537-c2. Source of the argument: the Madelung transform (E. Madelung, 1926), in
the Otto-Wasserstein form of M.-K. von Renesse (theorem quoted in https://arxiv.org/abs/2503.01537,
Section 11), written out rigorously here for potentials that depend on the density.

1. A wave function without zeros on a (simply connected) time interval times space has a continuous
   logarithm, which is as regular as the wave function; its imaginary part gives the phase.
2. Substituting `√q e^{iθ/ħ}` in the Schrödinger equation and separating real and imaginary parts
   gives the Hamilton-Jacobi equation with the extra term `ħ² Q(q|Leb)` and the continuity equation.
3. The first variation of `I(·|m)` at `p` is `Q(p|m)`: differentiation under the integral sign for
   compactly supported perturbations, then one integration by parts.
4. A continuous first variation is unique up to a constant, so Newton equation and Hamilton-Jacobi
   equation agree up to a function of time.
-/

namespace OMA.S_arxiv_2503_01537_c2

open MeasureTheory Set
open scoped Gradient InnerProductSpace ContDiff Laplacian

/-- the i-th basis vector -/
noncomputable def ee {n : ℕ} (i : Fin n) : Conf n := EuclideanSpace.single i (1 : ℝ)

/-- partial derivative -/
noncomputable def pd {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (i : Fin n)
    (f : Conf n → F) (x : Conf n) : F := fderiv ℝ f x (ee i)

section basics
variable {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma grad_apply (f : Conf n → ℝ) (x : Conf n) (i : Fin n) : (∇ f x) i = pd i f x := by
  have h : inner ℝ (∇ f x) (ee i) = fderiv ℝ f x (ee i) := by
    rw [gradient, InnerProductSpace.toDual_symm_apply]
  rw [pd, ← h, ee, EuclideanSpace.inner_single_right]
  simp

lemma norm_grad_sq (f : Conf n → ℝ) (x : Conf n) : ‖∇ f x‖ ^ 2 = ∑ i, pd i f x ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [grad_apply]

lemma inner_grad (f g : Conf n → ℝ) (x : Conf n) :
    inner ℝ (∇ f x) (∇ g x) = ∑ i, pd i f x * pd i g x := by
  rw [PiLp.inner_apply]
  simp [grad_apply, mul_comm]

lemma pd_contDiff {k : ℕ} {f : Conf n → F} (hf : ContDiff ℝ ((k + 1 : ℕ) : ℕ∞) f) (i : Fin n) :
    ContDiff ℝ (k : ℕ∞) (pd i f) := by
  unfold pd
  exact (hf.fderiv_right (m := ((k : ℕ∞) : WithTop ℕ∞)) (by norm_cast)).clm_apply contDiff_const

lemma lap_eq {f : Conf n → F} (hf : ContDiff ℝ 2 f) (x : Conf n) :
    (Δ f) x = ∑ i, pd i (pd i f) x := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis f
    (EuclideanSpace.basisFun (Fin n) ℝ)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_two_apply]
  have h1 : DifferentiableAt ℝ (fderiv ℝ f) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)) x
  have h2 : fderiv ℝ (fun y => fderiv ℝ f y (ee i)) x (ee i)
      = (fderiv ℝ (fderiv ℝ f) x (ee i)) (ee i) := by
    rw [fderiv_clm_apply h1 (differentiableAt_const _)]
    simp
  unfold pd
  rw [h2]
  simp [ee]

lemma gradient_eq_zero_const {f : Conf n → ℝ} (hf : Differentiable ℝ f)
    (h : ∀ x, ∇ f x = 0) (x y : Conf n) : f x = f y := by
  refine is_const_of_fderiv_eq_zero (𝕜 := ℝ) hf (fun z => ?_) x y
  have := h z
  rw [gradient] at this
  simpa using this

lemma pd_add {f g : Conf n → F} {x : Conf n} (i : Fin n) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : pd i (fun y => f y + g y) x = pd i f x + pd i g x := by
  unfold pd
  rw [fderiv_fun_add hf hg]; rfl

lemma pd_const_mul {f : Conf n → ℝ} {x : Conf n} (i : Fin n) (c : ℝ)
    (hf : DifferentiableAt ℝ f x) : pd i (fun y => c * f y) x = c * pd i f x := by
  unfold pd
  rw [fderiv_const_mul hf]; rfl

lemma pd_mul {f g : Conf n → ℝ} {x : Conf n} (i : Fin n) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y * g y) x = pd i f x * g x + f x * pd i g x := by
  unfold pd
  rw [fderiv_fun_mul hf hg]
  simp; ring

lemma pd_mulC {f g : Conf n → ℂ} {x : Conf n} (i : Fin n) (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) :
    pd i (fun y => f y * g y) x = pd i f x * g x + f x * pd i g x := by
  unfold pd
  rw [fderiv_fun_mul hf hg]
  simp; ring

lemma pd_exp {f : Conf n → ℝ} {x : Conf n} (i : Fin n) (hf : DifferentiableAt ℝ f x) :
    pd i (fun y => Real.exp (f y)) x = Real.exp (f x) * pd i f x := by
  unfold pd
  rw [hf.hasFDerivAt.exp.fderiv]; simp

lemma pd_cexp {f : Conf n → ℂ} {x : Conf n} (i : Fin n) (hf : DifferentiableAt ℝ f x) :
    pd i (fun y => Complex.exp (f y)) x = Complex.exp (f x) * pd i f x := by
  unfold pd
  rw [hf.hasFDerivAt.cexp.fderiv]; simp

lemma lap_exp {f : Conf n → ℝ} (hf : ContDiff ℝ 2 f) (x : Conf n) :
    (Δ (fun y => Real.exp (f y))) x
      = Real.exp (f x) * ∑ i, (pd i f x ^ 2 + pd i (pd i f) x) := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  rw [lap_eq (by fun_prop), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : pd i (fun y => Real.exp (f y)) = fun y => Real.exp (f y) * pd i f y :=
    funext fun y => pd_exp i (hd y)
  have h2 : Differentiable ℝ (pd i f) :=
    (pd_contDiff (k := 1) (by exact_mod_cast hf) i).differentiable (by norm_num)
  rw [h1, pd_mul i (by fun_prop) (h2 x), pd_exp i (hd x)]
  ring

lemma lap_cexp {f : Conf n → ℂ} (hf : ContDiff ℝ 2 f) (x : Conf n) :
    (Δ (fun y => Complex.exp (f y))) x
      = Complex.exp (f x) * ∑ i, (pd i f x ^ 2 + pd i (pd i f) x) := by
  have hd : Differentiable ℝ f := hf.differentiable (by norm_num)
  rw [lap_eq (by fun_prop), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : pd i (fun y => Complex.exp (f y)) = fun y => Complex.exp (f y) * pd i f y :=
    funext fun y => pd_cexp i (hd y)
  have h2 : Differentiable ℝ (pd i f) :=
    (pd_contDiff (k := 1) (by exact_mod_cast hf) i).differentiable (by norm_num)
  rw [h1, pd_mulC i (by fun_prop) (h2 x), pd_cexp i (hd x)]
  ring

end basics

section potential
variable {n : ℕ}

/-- half log ratio -/
noncomputable def hl (p m : Conf n → ℝ) (x : Conf n) : ℝ := (1 / 2) * (Real.log (p x) - Real.log (m x))

lemma hl_contDiff {p m : Conf n → ℝ} (hp : ContDiff ℝ 3 p) (hp0 : ∀ x, 0 < p x)
    (hm : ContDiff ℝ 3 m) (hm0 : ∀ x, 0 < m x) : ContDiff ℝ 3 (hl p m) := by
  unfold hl
  exact contDiff_const.mul ((hp.log fun x => (hp0 x).ne').sub (hm.log fun x => (hm0 x).ne'))

lemma sqrt_ratio {p m : Conf n → ℝ} (hp0 : ∀ x, 0 < p x) (hm0 : ∀ x, 0 < m x) (x : Conf n) :
    √(p x / m x) = Real.exp (hl p m x) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos (hp0 x) (hm0 x)),
    Real.log_div (hp0 x).ne' (hm0 x).ne', hl]
  ring_nf

/-- The quantum potential in logarithmic coordinates. -/
lemma qp_eq {p m : Conf n → ℝ} (hp : ContDiff ℝ 3 p) (hp0 : ∀ x, 0 < p x)
    (hm : ContDiff ℝ 3 m) (hm0 : ∀ x, 0 < m x) (x : Conf n) :
    quantumPotential p m x = -∑ i, (pd i (hl m leb) x * pd i (hl p m) x
      + (pd i (hl p m) x ^ 2 + pd i (pd i (hl p m)) x) / 2) := by
  have hR := hl_contDiff hp hp0 hm hm0
  have h1 : (fun y => √(p y / m y)) = fun y => Real.exp (hl p m y) :=
    funext fun y => sqrt_ratio hp0 hm0 y
  have h2 : (fun y => Real.log (√(m y))) = hl m leb := by
    funext y
    rw [Real.log_sqrt (hm0 y).le, hl, leb]
    simp; ring
  unfold quantumPotential
  rw [h1, h2, sqrt_ratio hp0 hm0 x, lap_exp (hR.of_le (by norm_num)), inner_grad]
  have h3 : ∀ i, pd i (fun y => Real.exp (hl p m y)) x = Real.exp (hl p m x) * pd i (hl p m) x :=
    fun i => pd_exp i ((hR.differentiable (by norm_num)) x)
  simp only [h3]
  have h4 : ∑ i, pd i (hl m leb) x * (Real.exp (hl p m x) * pd i (hl p m) x)
      = Real.exp (hl p m x) * ∑ i, pd i (hl m leb) x * pd i (hl p m) x := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have h5 : ∀ A B : Fin n → ℝ, ∑ i, (A i + B i / 2) = ∑ i, A i + (∑ i, B i) / 2 := by
    intro A B
    rw [Finset.sum_add_distrib, Finset.sum_div]
  rw [h4, h5]
  have := (Real.exp_pos (hl p m x)).ne'
  field_simp

lemma leb_contDiff : ContDiff ℝ 3 (leb : Conf n → ℝ) := contDiff_const
lemma leb_pos : ∀ x : Conf n, 0 < leb x := fun _ => one_pos

lemma qp_contDiff {p m : Conf n → ℝ} (hp : ContDiff ℝ 3 p) (hp0 : ∀ x, 0 < p x)
    (hm : ContDiff ℝ 3 m) (hm0 : ∀ x, 0 < m x) : ContDiff ℝ 1 (quantumPotential p m) := by
  rw [show quantumPotential p m = _ from funext (qp_eq hp hp0 hm hm0)]
  have hR := hl_contDiff hp hp0 hm hm0
  have hM := hl_contDiff hm hm0 leb_contDiff leb_pos
  refine ContDiff.neg (ContDiff.sum fun i _ => ?_)
  have a1 : ContDiff ℝ 2 (pd i (hl p m)) := by
    exact_mod_cast pd_contDiff (k := 2) (by exact_mod_cast hR) i
  have a2 : ContDiff ℝ 1 (pd i (pd i (hl p m))) := by
    exact_mod_cast pd_contDiff (k := 1) (by exact_mod_cast a1) i
  have a3 : ContDiff ℝ 2 (pd i (hl m leb)) := by
    exact_mod_cast pd_contDiff (k := 2) (by exact_mod_cast hM) i
  have a1' : ContDiff ℝ 1 (pd i (hl p m)) := a1.of_le (by norm_num)
  have a3' : ContDiff ℝ 1 (pd i (hl m leb)) := a3.of_le (by norm_num)
  exact (a3'.mul a1').add (((a1'.pow 2).add a2).div_const 2)

end potential

section variation
variable {n : ℕ}

lemma int_test {φ h : Conf n → ℝ} (hφ : Continuous φ) (hh : Continuous h)
    (hc : HasCompactSupport h) : Integrable (fun x => φ x * h x) :=
  (hφ.mul hh).integrable_of_hasCompactSupport hc.mul_left

lemma fv_add {U W : (Conf n → ℝ) → ℝ} {p φ ψ : Conf n → ℝ} (hφ : Continuous φ)
    (hψ : Continuous ψ) (h1 : IsFirstVariation U p φ) (h2 : IsFirstVariation W p ψ) :
    IsFirstVariation (fun r => U r + W r) p (fun x => φ x + ψ x) := by
  intro h hh hc h0
  have := (h1 h hh hc h0).add (h2 h hh hc h0)
  rw [← integral_add (int_test hφ hh.continuous hc) (int_test hψ hh.continuous hc)] at this
  simpa [add_mul] using! this

lemma fv_const_mul {U : (Conf n → ℝ) → ℝ} {p φ : Conf n → ℝ} (c : ℝ)
    (h1 : IsFirstVariation U p φ) :
    IsFirstVariation (fun r => c * U r) p (fun x => c * φ x) := by
  intro h hh hc h0
  have := (h1 h hh hc h0).const_mul c
  rw [← integral_const_mul] at this
  simpa [mul_assoc] using this

lemma fv_add_const {U : (Conf n → ℝ) → ℝ} {p φ : Conf n → ℝ} (c : ℝ) (hφ : Continuous φ)
    (h1 : IsFirstVariation U p φ) : IsFirstVariation U p (fun x => φ x + c) := by
  intro h hh hc h0
  have h2 := h1 h hh hc h0
  have : ∫ x, (φ x + c) * h x = ∫ x, φ x * h x := by
    simp only [add_mul]
    rw [integral_add (int_test hφ hh.continuous hc)
      ((hh.continuous.integrable_of_hasCompactSupport hc).const_mul c), integral_const_mul, h0]
    simp
  rw [this]; exact h2

/-- A continuous first variation is unique up to an additive constant. -/
lemma fv_unique {U : (Conf n → ℝ) → ℝ} {p φ ψ : Conf n → ℝ} (hφ : Continuous φ)
    (hψ : Continuous ψ) (h1 : IsFirstVariation U p φ) (h2 : IsFirstVariation U p ψ) :
    ∃ c : ℝ, ∀ x, φ x = ψ x + c := by
  have hz : ∀ h : Conf n → ℝ, ContDiff ℝ ∞ h → HasCompactSupport h → ∫ x, h x = 0 →
      ∫ x, (φ x - ψ x) * h x = 0 := by
    intro h hh hc h0
    have := (h1 h hh hc h0).unique (h2 h hh hc h0)
    simp only [sub_mul]
    rw [integral_sub (int_test hφ hh.continuous hc) (int_test hψ hh.continuous hc), this, sub_self]
  let b : ContDiffBump (0 : Conf n) := default
  let χ : Conf n → ℝ := b.normed volume
  have χs : ContDiff ℝ ∞ χ := b.contDiff_normed
  have χc : HasCompactSupport χ := b.hasCompactSupport_normed
  have χi : ∫ x, χ x = 1 := b.integral_normed
  have hf : Continuous fun x => φ x - ψ x := hφ.sub hψ
  refine ⟨∫ x, (φ x - ψ x) * χ x, ?_⟩
  set c := ∫ x, (φ x - ψ x) * χ x with hcdef
  have hfc : Continuous fun x => φ x - ψ x - c := hf.sub continuous_const
  have hae : ∀ᵐ x ∂(volume : Measure (Conf n)), φ x - ψ x - c = 0 := by
    refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hfc.locallyIntegrable ?_
    intro g hg hgc
    have gi : Integrable g := hg.continuous.integrable_of_hasCompactSupport hgc
    have χint : Integrable χ := χs.continuous.integrable_of_hasCompactSupport χc
    set a := ∫ x, g x with ha
    have hcs : HasCompactSupport (fun x => g x - a * χ x) :=
      hgc.sub (χc.mul_left (f := fun _ => a))
    have h3 := hz (fun x => g x - a * χ x) (hg.sub (contDiff_const.mul χs)) hcs (by
      rw [integral_sub gi (χint.const_mul a), integral_const_mul, χi]; simp [ha])
    have e1 : ∀ x, (φ x - ψ x) * (g x - a * χ x)
        = (φ x - ψ x) * g x - a * ((φ x - ψ x) * χ x) := fun x => by ring
    simp only [e1] at h3
    rw [integral_sub (int_test hf hg.continuous hgc)
      ((int_test hf χs.continuous χc).const_mul a), integral_const_mul, ← hcdef] at h3
    have e2 : ∀ x, g x • (φ x - ψ x - c) = (φ x - ψ x) * g x - c * g x := fun x => by
      simp only [smul_eq_mul]; ring
    simp only [e2]
    rw [integral_sub (int_test hf hg.continuous hgc) (gi.const_mul c), integral_const_mul, ← ha]
    linarith
  have := (Continuous.ae_eq_iff_eq volume hfc (continuous_const (y := (0 : ℝ)))).1 hae
  intro x
  have h5 : φ x - ψ x - c = 0 := congrFun this x
  linarith

lemma pd_sqrt {f : Conf n → ℝ} {x : Conf n} (i : Fin n) (hf : DifferentiableAt ℝ f x)
    (h0 : 0 < f x) : pd i (fun y => √(f y)) x = pd i f x / (2 * √(f x)) := by
  unfold pd
  rw [(hf.hasFDerivAt.sqrt h0.ne').fderiv]
  simp; ring

lemma pd_zero_off {k : Conf n → ℝ} {x : Conf n} (i : Fin n) (hx : x ∉ tsupport k) :
    pd i k x = 0 := by
  have : fderiv ℝ k x = 0 := by
    by_contra h
    exact hx (support_fderiv_subset ℝ (Function.mem_support.2 h))
  simp [pd, this]

lemma ratio_eq {p m : Conf n → ℝ} (hp0 : ∀ x, 0 < p x) (hm0 : ∀ x, 0 < m x) (x : Conf n) :
    p x / m x = Real.exp (2 * hl p m x) := by
  rw [← Real.exp_log (div_pos (hp0 x) (hm0 x)), Real.log_div (hp0 x).ne' (hm0 x).ne', hl]
  ring_nf

/-- The integrand of the Fisher information of `p + τ h`. -/
noncomputable def GG (ρ k m : Conf n → ℝ) (τ : ℝ) (x : Conf n) : ℝ :=
  (∑ i, (pd i ρ x + τ * pd i k x) ^ 2) * m x / (4 * (ρ x + τ * k x))

/-- Its derivative in `τ`. -/
noncomputable def GG' (ρ k m : Conf n → ℝ) (τ : ℝ) (x : Conf n) : ℝ :=
  ((∑ i, 2 * (pd i ρ x + τ * pd i k x) * pd i k x) * m x * (4 * (ρ x + τ * k x))
    - (∑ i, (pd i ρ x + τ * pd i k x) ^ 2) * m x * (4 * k x)) / (4 * (ρ x + τ * k x)) ^ 2

lemma GG_deriv (ρ k m : Conf n → ℝ) (τ : ℝ) (x : Conf n) (h : 0 < ρ x + τ * k x) :
    HasDerivAt (fun s => GG ρ k m s x) (GG' ρ k m τ x) τ := by
  unfold GG GG'
  have h1 : ∀ i : Fin n, HasDerivAt (fun s => (pd i ρ x + s * pd i k x) ^ 2)
      (2 * (pd i ρ x + τ * pd i k x) * pd i k x) τ := by
    intro i
    have := (((hasDerivAt_id τ).mul_const (pd i k x)).const_add (pd i ρ x)).fun_pow 2
    simpa using this
  have h2 := (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => h1 i).mul_const (m x)
  have h3 : HasDerivAt (fun s => 4 * (ρ x + s * k x)) (4 * k x) τ := by
    have := (((hasDerivAt_id τ).mul_const (k x)).const_add (ρ x)).const_mul 4
    simpa using this
  exact h2.div h3 (by positivity)

/-- The first variation of the Fisher information is the quantum potential. -/
lemma fisher_var {p m : Conf n → ℝ} (hp : ContDiff ℝ 3 p) (hp0 : ∀ x, 0 < p x)
    (hm : ContDiff ℝ 3 m) (hm0 : ∀ x, 0 < m x) (hfin : FiniteFisher p m) :
    IsFirstVariation (fun r => fisherInfo r m) p (quantumPotential p m) := by
  intro h hh hc _
  set ρ : Conf n → ℝ := fun x => p x / m x with hρ
  set k : Conf n → ℝ := fun x => h x / m x with hk
  have ρs : ContDiff ℝ 3 ρ := hp.div hm fun x => (hm0 x).ne'
  have ks : ContDiff ℝ 3 k := (show ContDiff ℝ 3 h by exact_mod_cast contDiff_infty.1 hh 3).div hm fun x => (hm0 x).ne'
  have ρ0 : ∀ x, 0 < ρ x := fun x => div_pos (hp0 x) (hm0 x)
  have kc : HasCompactSupport k := by
    have : k = fun x => h x * (m x)⁻¹ := by funext x; simp [hk, div_eq_mul_inv]
    rw [this]; exact hc.mul_right
  have ρd : Differentiable ℝ ρ := ρs.differentiable (by norm_num)
  have kd : Differentiable ℝ k := ks.differentiable (by norm_num)
  have ρic : ∀ i, Continuous (pd i ρ) := fun i =>
    (pd_contDiff (k := 2) (by exact_mod_cast ρs) i).continuous
  have kic : ∀ i, Continuous (pd i k) := fun i =>
    (pd_contDiff (k := 2) (by exact_mod_cast ks) i).continuous
  have hratio : ∀ τ x, (p x + τ * h x) / m x = ρ x + τ * k x := fun τ x => by
    simp only [hρ, hk]; ring
  -- positivity for small τ
  obtain ⟨C, hC⟩ : ∃ C, ∀ x, ‖k x / ρ x‖ ≤ C := by
    have h1 : HasCompactSupport fun x => k x * (ρ x)⁻¹ := kc.mul_right
    obtain ⟨C, hC⟩ := h1.exists_bound_of_continuous
      (kd.continuous.mul (ρd.continuous.inv₀ fun x => (ρ0 x).ne'))
    exact ⟨C, fun x => by simpa [div_eq_mul_inv] using hC x⟩
  have C0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set δ : ℝ := 1 / (C + 1) with hδ
  have δ0 : 0 < δ := by positivity
  have hpos : ∀ τ : ℝ, |τ| ≤ δ → ∀ x, 0 < ρ x + τ * k x := by
    intro τ hτ x
    have h1 : ρ x + τ * k x = ρ x * (1 + τ * (k x / ρ x)) := by
      have := (ρ0 x).ne'
      field_simp
    have h2 : |τ * (k x / ρ x)| ≤ δ * C := by
      rw [abs_mul]
      exact mul_le_mul hτ (hC x) (abs_nonneg _) δ0.le
    have h3 : δ * C < 1 := by
      rw [hδ, div_mul_eq_mul_div, one_mul, div_lt_one (by positivity)]; linarith
    have h4 := (abs_le.1 h2).1
    rw [h1]
    exact mul_pos (ρ0 x) (by linarith)
  have hGG : ∀ τ : ℝ, |τ| ≤ δ → ∀ x,
      ‖∇ (fun y => √((p y + τ * h y) / m y)) x‖ ^ 2 * m x = GG ρ k m τ x := by
    intro τ hτ x
    have h1 : (fun y => √((p y + τ * h y) / m y)) = fun y => √(ρ y + τ * k y) :=
      funext fun y => by rw [hratio]
    have h2 := hpos τ hτ x
    have hd : DifferentiableAt ℝ (fun y => ρ y + τ * k y) x :=
      (ρd x).add ((kd x).const_mul τ)
    have h3 : ∀ i, pd i (fun y => √(ρ y + τ * k y)) x
        = (pd i ρ x + τ * pd i k x) / (2 * √(ρ x + τ * k x)) := by
      intro i
      rw [pd_sqrt i hd h2, pd_add i (ρd x) ((kd x).const_mul τ), pd_const_mul i τ (kd x)]
    rw [h1, norm_grad_sq]
    simp only [h3, div_pow, mul_pow, Real.sq_sqrt h2.le]
    rw [← Finset.sum_div, GG]
    norm_num
    ring
  have hU : ∀ τ : ℝ, |τ| ≤ δ →
      fisherInfo (fun x => p x + τ * h x) m = (1 / 2) * ∫ x, GG ρ k m τ x := by
    intro τ hτ
    unfold fisherInfo
    congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => hGG τ hτ x)
  have hball : ∀ τ ∈ Metric.ball (0 : ℝ) δ, |τ| ≤ δ := by
    intro τ hτ
    have := Metric.mem_ball.1 hτ
    rw [Real.dist_eq, sub_zero] at this
    exact this.le
  -- uniform bound
  obtain ⟨B, hB⟩ : ∃ B, ∀ z ∈ Icc (-δ) δ ×ˢ tsupport k, ‖GG' ρ k m z.1 z.2‖ ≤ B := by
    refine (isCompact_Icc.prod kc).exists_bound_of_continuousOn ?_
    have hz : ∀ z ∈ Icc (-δ) δ ×ˢ tsupport k, (4 * (ρ z.2 + z.1 * k z.2)) ^ 2 ≠ 0 := by
      intro z hz
      have := hpos z.1 (abs_le.2 ⟨hz.1.1, hz.1.2⟩) z.2
      positivity
    unfold GG'
    refine ContinuousOn.div (Continuous.continuousOn ?_) (Continuous.continuousOn ?_) hz
    · have a1 := ρd.continuous
      have a2 := kd.continuous
      have a3 := hm.continuous
      fun_prop
    · have a1 := ρd.continuous
      have a2 := kd.continuous
      fun_prop
  have cont0 : ∀ τ : ℝ, |τ| ≤ δ → Continuous (GG ρ k m τ) := by
    intro τ hτ
    have a1 := ρd.continuous
    have a2 := kd.continuous
    have a3 := hm.continuous
    unfold GG
    refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
    have := hpos τ hτ x
    positivity
  have cont1 : Continuous (GG' ρ k m 0) := by
    have a1 := ρd.continuous
    have a2 := kd.continuous
    have a3 := hm.continuous
    unfold GG'
    refine Continuous.div (by fun_prop) (by fun_prop) fun x => ?_
    have := hpos 0 (by simpa using δ0.le) x
    positivity
  have hint0 : Integrable (GG ρ k m 0) := by
    have h1 : (fun x => ‖∇ (fun y => √(p y / m y)) x‖ ^ 2 * m x) = GG ρ k m 0 := by
      funext x
      rw [← hGG 0 (by simpa using δ0.le) x]
      simp
    rw [← h1]; exact hfin
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := GG ρ k m) (F' := GG' ρ k m) (x₀ := (0 : ℝ)) (s := Metric.ball 0 δ)
    (bound := (tsupport k).indicator fun _ => B)
    (Metric.ball_mem_nhds _ δ0)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds _ δ0) fun τ hτ =>
      (cont0 τ (hball τ hτ)).aestronglyMeasurable)
    hint0 cont1.aestronglyMeasurable
    (Filter.Eventually.of_forall fun x τ hτ => by
      by_cases hx : x ∈ tsupport k
      · rw [indicator_of_mem hx]
        exact hB (τ, x) ⟨abs_le.1 (hball τ hτ), hx⟩
      · rw [indicator_of_notMem hx]
        have h1 : k x = 0 := image_eq_zero_of_notMem_tsupport hx
        have h2 : ∀ i, pd i k x = 0 := fun i => pd_zero_off i hx
        simp [GG', h1, h2])
    ((integrable_indicator_iff kc.isClosed.measurableSet).2
      (integrableOn_const (hs := kc.measure_lt_top.ne)))
    (Filter.Eventually.of_forall fun x τ hτ =>
      GG_deriv ρ k m τ x (hpos τ (hball τ hτ) x))).2
  -- identify the derivative
  have hval : (1 / 2) * ∫ x, GG' ρ k m 0 x = ∫ x, quantumPotential p m x * h x := by
    have hR := hl_contDiff hp hp0 hm hm0
    have hM := hl_contDiff hm hm0 leb_contDiff leb_pos
    set R := hl p m with hRdef
    set M := hl m leb with hMdef
    have Rd : Differentiable ℝ R := hR.differentiable (by norm_num)
    have Md : Differentiable ℝ M := hM.differentiable (by norm_num)
    have R1 : ∀ i, ContDiff ℝ 2 (pd i R) := fun i => by
      exact_mod_cast pd_contDiff (k := 2) (by exact_mod_cast hR) i
    have R2 : ∀ i, ContDiff ℝ 1 (pd i (pd i R)) := fun i => by
      exact_mod_cast pd_contDiff (k := 1) (by exact_mod_cast R1 i) i
    have M1 : ∀ i, ContDiff ℝ 2 (pd i M) := fun i => by
      exact_mod_cast pd_contDiff (k := 2) (by exact_mod_cast hM) i
    have md : Differentiable ℝ m := hm.differentiable (by norm_num)
    have R1d : ∀ i, Differentiable ℝ (pd i R) := fun i => (R1 i).differentiable (by norm_num)
    have ρi : ∀ i x, pd i ρ x = ρ x * (2 * pd i R x) := by
      intro i x
      have h1 : ρ = fun y => Real.exp (2 * R y) := funext fun y => ratio_eq hp0 hm0 y
      have h2 : pd i (fun y => Real.exp (2 * R y)) x = Real.exp (2 * R x) * (2 * pd i R x) := by
        rw [pd_exp i ((Rd x).const_mul 2), pd_const_mul i 2 (Rd x)]
      calc pd i ρ x = pd i (fun y => Real.exp (2 * R y)) x := by rw [← h1]
        _ = _ := by rw [h2, ← ratio_eq hp0 hm0 x]
    have mi : ∀ i x, pd i m x = m x * (2 * pd i M x) := by
      intro i x
      have h0 : ∀ y, m y = Real.exp (2 * M y) := fun y => by
        have := ratio_eq hm0 (leb_pos (n := n)) y
        simpa [leb] using this
      have h1 : m = fun y => Real.exp (2 * M y) := funext h0
      have h2 : pd i (fun y => Real.exp (2 * M y)) x = Real.exp (2 * M x) * (2 * pd i M x) := by
        rw [pd_exp i ((Md x).const_mul 2), pd_const_mul i 2 (Md x)]
      calc pd i m x = pd i (fun y => Real.exp (2 * M y)) x := by rw [← h1]
        _ = _ := by rw [h2, ← h0 x]
    have hhk : ∀ x, h x = m x * k x := fun x => by
      have := (hm0 x).ne'
      simp only [hk]; field_simp
    have e1 : ∀ x, GG' ρ k m 0 x
        = ∑ i, ((pd i R x * m x) * pd i k x - (pd i R x ^ 2 * m x) * k x) := by
      intro x
      have := (ρ0 x).ne'
      unfold GG'
      simp only [zero_mul, add_zero, ρi]
      rw [Finset.sum_sub_distrib]
      have a1 : ∑ i, 2 * (ρ x * (2 * pd i R x)) * pd i k x
          = 4 * ρ x * ∑ i, pd i R x * pd i k x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      have a2 : ∑ i, (ρ x * (2 * pd i R x)) ^ 2 = 4 * ρ x ^ 2 * ∑ i, pd i R x ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      have a3 : ∑ i, pd i R x * m x * pd i k x = m x * ∑ i, pd i R x * pd i k x := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      have a4 : ∑ i, pd i R x ^ 2 * m x * k x = m x * k x * ∑ i, pd i R x ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      rw [a1, a2, a3, a4]
      field_simp
    have kcont := kd.continuous
    have mc := hm.continuous
    have R1c : ∀ i, Continuous (pd i R) := fun i => (R1 i).continuous
    have R2c : ∀ i, Continuous (pd i (pd i R)) := fun i => (R2 i).continuous
    have M1c : ∀ i, Continuous (pd i M) := fun i => (M1 i).continuous
    have kicc : ∀ i, HasCompactSupport (pd i k) := fun i => by
      refine HasCompactSupport.intro kc fun x hx => pd_zero_off i hx
    have pRm : ∀ i x, pd i (fun y => pd i R y * m y) x
        = pd i (pd i R) x * m x + pd i R x * (m x * (2 * pd i M x)) := fun i x => by
      rw [pd_mul i (R1d i x) (md x), mi]
    have I1 : ∀ i, Integrable fun x => (pd i R x * m x) * pd i k x := fun i =>
      int_test ((R1c i).mul mc) (kic i) (kicc i)
    have I2 : ∀ i, Integrable fun x => (pd i R x ^ 2 * m x) * k x := fun i =>
      int_test (((R1c i).pow 2).mul mc) kcont kc
    have I3 : ∀ i, Integrable fun x => pd i (fun y => pd i R y * m y) x * k x := fun i => by
      simp only [pRm]
      exact int_test (by have := R1c i; have := R2c i; have := M1c i; fun_prop) kcont kc
    have ibp : ∀ i, ∫ x, (pd i R x * m x) * pd i k x
        = -∫ x, pd i (fun y => pd i R y * m y) x * k x := by
      intro i
      exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable (μ := volume) (v := ee i)
        (f := fun y => pd i R y * m y) (g := k) (I3 i) (I1 i)
        (int_test ((R1c i).mul mc) kcont kc)
        (fun x _ => (R1d i x).mul (md x)) (fun x _ => kd x)
    have e2 : ∫ x, GG' ρ k m 0 x
        = ∑ i, (-(∫ x, pd i (fun y => pd i R y * m y) x * k x)
            - ∫ x, (pd i R x ^ 2 * m x) * k x) := by
      have I12 : ∀ i, Integrable fun x =>
          (pd i R x * m x) * pd i k x - (pd i R x ^ 2 * m x) * k x := fun i => (I1 i).sub (I2 i)
      simp only [e1]
      rw [integral_finsetSum _ fun i _ => I12 i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_sub (I1 i) (I2 i), ibp i]
    have e3 : ∫ x, quantumPotential p m x * h x
        = ∑ i, (1 / 2) * (-(∫ x, pd i (fun y => pd i R y * m y) x * k x)
            - ∫ x, (pd i R x ^ 2 * m x) * k x) := by
      have e4 : ∀ x, quantumPotential p m x * h x
          = ∑ i, (1 / 2) * (-(pd i (fun y => pd i R y * m y) x * k x)
              - (pd i R x ^ 2 * m x) * k x) := by
        intro x
        rw [qp_eq hp hp0 hm hm0 x, hhk x, ← Finset.sum_neg_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pRm]
        ring
      have I3n : ∀ i, Integrable fun x => -(pd i (fun y => pd i R y * m y) x * k x) :=
        fun i => (I3 i).neg
      have I32 : ∀ i, Integrable fun x => (1 / 2) * (-(pd i (fun y => pd i R y * m y) x * k x)
              - (pd i R x ^ 2 * m x) * k x) := fun i => ((I3n i).sub (I2 i)).const_mul _
      simp only [e4]
      rw [integral_finsetSum _ fun i _ => I32 i]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_const_mul, integral_sub (I3n i) (I2 i), integral_neg]
    rw [e2, e3, Finset.mul_sum]
  rw [← hval]
  refine (hmain.const_mul (1 / 2)).congr_of_eventuallyEq ?_
  exact Filter.eventually_of_mem (Metric.ball_mem_nhds _ δ0) fun τ hτ => hU τ (hball τ hτ)

end variation

section slices
variable {n : ℕ} {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma c3_at {J : Set ℝ} (hJ : IsOpen J) {f : ℝ → Conf n → F} (hf : C3On J f) {t : ℝ}
    (ht : t ∈ J) (x : Conf n) :
    ContDiffAt ℝ 3 (fun z : ℝ × Conf n => f z.1 z.2) (t, x) :=
  ContDiffOn.contDiffAt hf ((hJ.prod isOpen_univ).mem_nhds ⟨ht, mem_univ _⟩)

lemma c3_slice {J : Set ℝ} (hJ : IsOpen J) {f : ℝ → Conf n → F} (hf : C3On J f) {t : ℝ}
    (ht : t ∈ J) : ContDiff ℝ 3 (f t) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  have h1 : ContDiffAt ℝ 3 (fun y : Conf n => (t, y)) x := by fun_prop
  exact (c3_at hJ hf ht x).comp x h1

lemma c3_time {J : Set ℝ} (hJ : IsOpen J) {f : ℝ → Conf n → F} (hf : C3On J f) {t : ℝ}
    (ht : t ∈ J) (x : Conf n) : DifferentiableAt ℝ (fun s => f s x) t := by
  have h1 : ContDiffAt ℝ 3 (fun s : ℝ => (s, x)) t := by fun_prop
  exact ((c3_at hJ hf ht x).comp t h1).differentiableAt (by norm_num)

lemma c3_timeDeriv {J : Set ℝ} (hJ : IsOpen J) {f : ℝ → Conf n → F} (hf : C3On J f) {t : ℝ}
    (ht : t ∈ J) : ContDiff ℝ 1 (fun x => deriv (fun s => f s x) t) := by
  have h0 : (fun x => deriv (fun s => f s x) t)
      = fun x => fderiv ℝ (fun z : ℝ × Conf n => f z.1 z.2) (t, x) ((1 : ℝ), (0 : Conf n)) := by
    funext x
    have h1 : HasFDerivAt (fun z : ℝ × Conf n => f z.1 z.2)
        (fderiv ℝ (fun z : ℝ × Conf n => f z.1 z.2) (t, x)) (t, x) :=
      ((c3_at hJ hf ht x).differentiableAt (by norm_num)).hasFDerivAt
    have h2 : HasDerivAt (fun s : ℝ => (s, x)) ((1 : ℝ), (0 : Conf n)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    exact (h1.comp_hasDerivAt t h2).deriv
  rw [h0, contDiff_iff_contDiffAt]
  intro x
  have h3 : ContDiffAt ℝ 1 (fderiv ℝ (fun z : ℝ × Conf n => f z.1 z.2)) (t, x) :=
    (c3_at hJ hf ht x).fderiv_right (by norm_num)
  have h4 : ContDiffAt ℝ 1 (fun y : Conf n => (t, y)) x := by fun_prop
  exact (h3.comp x h4).clm_apply contDiffAt_const

end slices

section core
variable {n : ℕ}

lemma pd_ofReal {f : Conf n → ℝ} {x : Conf n} (i : Fin n) (hf : DifferentiableAt ℝ f x) :
    pd i (fun y => ((f y : ℝ) : ℂ)) x = ((pd i f x : ℝ) : ℂ) := by
  unfold pd
  have := (Complex.ofRealCLM.hasFDerivAt (x := f x)).comp x hf.hasFDerivAt
  have h2 : fderiv ℝ (fun y => ((f y : ℝ) : ℂ)) x = Complex.ofRealCLM.comp (fderiv ℝ f x) :=
    this.fderiv
  rw [h2]; simp

lemma pd_const_mulC {f : Conf n → ℂ} {x : Conf n} (i : Fin n) (c : ℂ)
    (hf : DifferentiableAt ℝ f x) : pd i (fun y => c * f y) x = c * pd i f x := by
  unfold pd
  rw [fderiv_const_mul hf]; rfl

lemma div_eq {q θ : Conf n → ℝ} (hq : ContDiff ℝ 3 q) (hθ : ContDiff ℝ 3 θ) (x : Conf n) :
    divergence (fun y => q y • ∇ θ y) x
      = ∑ i, (pd i q x * pd i θ x + q x * pd i (pd i θ) x) := by
  have qd : Differentiable ℝ q := hq.differentiable (by norm_num)
  have θ1 : ∀ i, Differentiable ℝ (pd i θ) := fun i =>
    (pd_contDiff (k := 2) (by exact_mod_cast hθ) i).differentiable (by norm_num)
  have hc : ∀ i, (fun y => (q y • ∇ θ y) i) = fun y => q y * pd i θ y := fun i => by
    funext y; simp [grad_apply]
  have hF : DifferentiableAt ℝ (fun y => q y • ∇ θ y) x := by
    rw [differentiableAt_euclidean]
    intro i
    rw [hc i]
    exact (qd x).mul (θ1 i x)
  unfold divergence
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : fderiv ℝ (fun y => (q y • ∇ θ y) i) x
      = (EuclideanSpace.proj i : Conf n →L[ℝ] ℝ).comp (fderiv ℝ (fun y => q y • ∇ θ y) x) :=
    ((EuclideanSpace.proj i : Conf n →L[ℝ] ℝ).hasFDerivAt.comp x hF.hasFDerivAt).fderiv
  have h2 : (fderiv ℝ (fun y => q y • ∇ θ y) x (ee i)) i
      = fderiv ℝ (fun y => (q y • ∇ θ y) i) x (ee i) := by rw [h1]; rfl
  have h3 := pd_mul i (qd x) (θ1 i x)
  rw [← h3, ← hc i]
  exact h2

lemma hl_leb_leb : hl (leb : Conf n → ℝ) leb = fun _ => 0 := by
  funext x; simp [hl]

lemma qp_leb {p : Conf n → ℝ} (hp : ContDiff ℝ 3 p) (hp0 : ∀ x, 0 < p x) (x : Conf n) :
    quantumPotential p leb x
      = -∑ i, (pd i (hl p leb) x ^ 2 + pd i (pd i (hl p leb)) x) / 2 := by
  rw [qp_eq hp hp0 leb_contDiff leb_pos, hl_leb_leb]
  simp [pd]

lemma wave_eq (ħ : ℝ) {q θ : ℝ → Conf n → ℝ} {t : ℝ} {x : Conf n} (h : 0 < q t x) :
    wave ħ q θ t x = Complex.exp (((hl (q t) leb x : ℝ) : ℂ)
      + Complex.I * ((θ t x / ħ : ℝ) : ℂ)) := by
  rw [Complex.exp_add, ← Complex.ofReal_exp, wave]
  congr 2
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos h, hl, leb]
  simp; ring_nf

/-- The Madelung computation at one point. -/
lemma core {ħ : ℝ} (hħ : 0 < ħ) {J : Set ℝ} (hJ : IsOpen J) {q θ : ℝ → Conf n → ℝ}
    (hq : C3On J q) (hθ : C3On J θ) (hq0 : ∀ t ∈ J, ∀ x, 0 < q t x) {t : ℝ} (ht : t ∈ J)
    (x : Conf n) (v : ℝ) :
    (-(Complex.I * (ħ : ℂ)) * deriv (fun s => wave ħ q θ s x) t
      - ((ħ : ℂ) ^ 2 / 2) * (Δ (wave ħ q θ t)) x + (v : ℂ) * wave ħ q θ t x = 0) ↔
    (deriv (fun s => θ s x) t + ‖∇ (θ t) x‖ ^ 2 / 2 + v
        + ħ ^ 2 * quantumPotential (q t) leb x = 0) ∧
      (deriv (fun s => q s x) t + divergence (fun y => q t y • ∇ (θ t) y) x = 0) := by
  have qs := c3_slice hJ hq ht
  have θs := c3_slice hJ hθ ht
  have q0 := hq0 t ht
  set R := hl (q t) leb with hRdef
  have hR : ContDiff ℝ 3 R := hl_contDiff qs q0 leb_contDiff leb_pos
  have Rd : Differentiable ℝ R := hR.differentiable (by norm_num)
  have θd : Differentiable ℝ (θ t) := θs.differentiable (by norm_num)
  have R1 : ∀ i, Differentiable ℝ (pd i R) := fun i =>
    (pd_contDiff (k := 2) (by exact_mod_cast hR) i).differentiable (by norm_num)
  have θ1 : ∀ i, Differentiable ℝ (pd i (θ t)) := fun i =>
    (pd_contDiff (k := 2) (by exact_mod_cast θs) i).differentiable (by norm_num)
  have hqx := (q0 x).ne'
  have hħ' := hħ.ne'
  -- time derivative
  have htime : deriv (fun s => wave ħ q θ s x) t = wave ħ q θ t x *
      (((deriv (fun s => q s x) t / (2 * q t x) : ℝ) : ℂ)
        + Complex.I * ((deriv (fun s => θ s x) t / ħ : ℝ) : ℂ)) := by
    have h1 : (fun s => wave ħ q θ s x) =ᶠ[nhds t] fun s =>
        Complex.exp (((hl (q s) leb x : ℝ) : ℂ) + Complex.I * ((θ s x / ħ : ℝ) : ℂ)) :=
      Filter.eventually_of_mem (hJ.mem_nhds ht) fun s hs => wave_eq ħ (hq0 s hs x)
    rw [h1.deriv_eq, wave_eq ħ (q0 x)]
    have d1 : HasDerivAt (fun s => hl (q s) leb x) (deriv (fun s => q s x) t / (2 * q t x)) t := by
      have := (((c3_time hJ hq ht x).hasDerivAt.log hqx).sub_const (Real.log (leb x))).const_mul
        (1 / 2)
      unfold hl
      convert! this using 1
      field_simp
    have d2 : HasDerivAt (fun s => θ s x / ħ) (deriv (fun s => θ s x) t / ħ) t :=
      (c3_time hJ hθ ht x).hasDerivAt.div_const ħ
    exact ((d1.ofReal_comp).add ((d2.ofReal_comp).const_mul Complex.I)).cexp.deriv
  -- space derivatives
  set S : Conf n → ℝ := fun y => θ t y / ħ with hS
  have Ss : ContDiff ℝ 3 S := θs.div_const ħ
  have Sd : Differentiable ℝ S := Ss.differentiable (by norm_num)
  have S1 : ∀ i, Differentiable ℝ (pd i S) := fun i =>
    (pd_contDiff (k := 2) (by exact_mod_cast Ss) i).differentiable (by norm_num)
  have Seq : ∀ y, S y = (1 / ħ) * θ t y := fun y => by simp only [hS]; ring
  have Si : ∀ i, pd i S = fun y => (1 / ħ) * pd i (θ t) y := fun i => by
    funext y
    rw [show S = fun y => (1 / ħ) * θ t y from funext Seq, pd_const_mul i _ (θd y)]
  have Sii : ∀ i, pd i (pd i S) x = (1 / ħ) * pd i (pd i (θ t)) x := fun i => by
    rw [Si i, pd_const_mul i _ (θ1 i x)]
  have hw : wave ħ q θ t = fun y => Complex.exp (((R y : ℝ) : ℂ) + Complex.I * ((S y : ℝ) : ℂ)) :=
    funext fun y => wave_eq ħ (q0 y)
  have ofd : ∀ {g : Conf n → ℝ}, Differentiable ℝ g → Differentiable ℝ fun y => ((g y : ℝ) : ℂ) :=
    fun hg => Complex.ofRealCLM.differentiable.comp hg
  have hLs : ContDiff ℝ 2 fun y => ((R y : ℝ) : ℂ) + Complex.I * ((S y : ℝ) : ℂ) := by
    have a1 : ContDiff ℝ 2 fun y => ((R y : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (hR.of_le (by norm_num))
    have a2 : ContDiff ℝ 2 fun y => ((S y : ℝ) : ℂ) :=
      Complex.ofRealCLM.contDiff.comp (Ss.of_le (by norm_num))
    exact a1.add (contDiff_const.mul a2)
  have pdL : ∀ {f g : Conf n → ℝ}, Differentiable ℝ f → Differentiable ℝ g → ∀ i y,
      pd i (fun y => ((f y : ℝ) : ℂ) + Complex.I * ((g y : ℝ) : ℂ)) y
        = ((pd i f y : ℝ) : ℂ) + Complex.I * ((pd i g y : ℝ) : ℂ) := by
    intro f g hf hg i y
    rw [pd_add i (ofd hf y) ((ofd hg y).const_mul _), pd_const_mulC i _ (ofd hg y),
      pd_ofReal i (hf y), pd_ofReal i (hg y)]
  have hspace : (Δ (wave ħ q θ t)) x = wave ħ q θ t x *
      ∑ i, ((((pd i R x : ℝ) : ℂ) + Complex.I * ((pd i S x : ℝ) : ℂ)) ^ 2
        + (((pd i (pd i R) x : ℝ) : ℂ) + Complex.I * ((pd i (pd i S) x : ℝ) : ℂ))) := by
    rw [hw, lap_cexp hLs]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 : pd i (fun y => ((R y : ℝ) : ℂ) + Complex.I * ((S y : ℝ) : ℂ))
        = fun y => ((pd i R y : ℝ) : ℂ) + Complex.I * ((pd i S y : ℝ) : ℂ) :=
      funext fun y => pdL Rd Sd i y
    rw [h1, pdL (R1 i) (S1 i)]
  have hw0 : wave ħ q θ t x ≠ 0 := by rw [wave_eq ħ (q0 x)]; exact Complex.exp_ne_zero _
  have qi : ∀ i, pd i (q t) x = q t x * (2 * pd i R x) := by
    intro i
    have h0 : ∀ y, q t y = Real.exp (2 * R y) := fun y => by
      have := ratio_eq q0 (leb_pos (n := n)) y
      simpa [leb] using this
    have h2 : pd i (fun y => Real.exp (2 * R y)) x = Real.exp (2 * R x) * (2 * pd i R x) := by
      rw [pd_exp i ((Rd x).const_mul 2), pd_const_mul i 2 (Rd x)]
    calc pd i (q t) x = pd i (fun y => Real.exp (2 * R y)) x := by rw [← funext h0]
      _ = _ := by rw [h2, ← h0 x]
  rw [div_eq qs θs, qp_leb qs q0, norm_grad_sq, htime, hspace, ← hRdef]
  set T := deriv (fun s => θ s x) t
  set P := deriv (fun s => q s x) t
  set A := ∑ i, pd i (θ t) x ^ 2 with hA
  set B := ∑ i, (pd i R x ^ 2 + pd i (pd i R) x) / 2 with hB
  set D := ∑ i, (pd i (q t) x * pd i (θ t) x + q t x * pd i (pd i (θ t)) x) with hD
  have hsum : ∑ i, ((((pd i R x : ℝ) : ℂ) + Complex.I * ((pd i S x : ℝ) : ℂ)) ^ 2
        + (((pd i (pd i R) x : ℝ) : ℂ) + Complex.I * ((pd i (pd i S) x : ℝ) : ℂ)))
      = ((2 * B - A / ħ ^ 2 : ℝ) : ℂ) + Complex.I * ((D / (ħ * q t x) : ℝ) : ℂ) := by
    have e1 : 2 * B - A / ħ ^ 2
        = ∑ i, (pd i R x ^ 2 + pd i (pd i R) x - pd i (θ t) x ^ 2 / ħ ^ 2) := by
      rw [hA, hB, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_div]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by ring
    have e2 : D / (ħ * q t x) = ∑ i, (2 * pd i R x * pd i (θ t) x + pd i (pd i (θ t)) x) / ħ := by
      rw [hD, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [qi]
      field_simp
    rw [e1, e2, Complex.ofReal_sum, Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Sii, Si]
    push_cast
    linear_combination (((pd i (θ t) x : ℝ) : ℂ) / (ħ : ℂ)) ^ 2 * Complex.I_sq
  rw [hsum]
  have hfac : -(Complex.I * (ħ : ℂ)) * (wave ħ q θ t x *
        (((P / (2 * q t x) : ℝ) : ℂ) + Complex.I * ((T / ħ : ℝ) : ℂ)))
      - ((ħ : ℂ) ^ 2 / 2) * (wave ħ q θ t x *
        (((2 * B - A / ħ ^ 2 : ℝ) : ℂ) + Complex.I * ((D / (ħ * q t x) : ℝ) : ℂ)))
      + (v : ℂ) * wave ħ q θ t x
      = wave ħ q θ t x * (((T + A / 2 + v + ħ ^ 2 * (-B) : ℝ) : ℂ)
        + Complex.I * ((-(ħ / (2 * q t x)) * (P + D) : ℝ) : ℂ)) := by
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    have hqc : ((q t x : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hqx
    have hħc : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ'
    push_cast
    field_simp
    ring_nf
    rw [hI]
    ring
  rw [hfac, mul_eq_zero, or_iff_right hw0]
  constructor
  · intro h
    have h1 := congrArg Complex.re h
    have h2 := congrArg Complex.im h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.zero_re, Complex.add_im, Complex.mul_im, Complex.zero_im] at h1 h2
    refine ⟨by linarith, ?_⟩
    have h3 : -(ħ / (2 * q t x)) * (P + D) = 0 := by linarith
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exfalso
      have : 0 < ħ / (2 * q t x) := div_pos hħ (by linarith [q0 x])
      linarith
    · exact h4
  · rintro ⟨h1, h2⟩
    rw [h1, h2]; simp

end core

section polar
variable {n : ℕ}

/-- A `C³` wave function without zeros on an open time interval has a `C³` phase. -/
lemma polar {ħ : ℝ} (hħ : 0 < ħ) {J : Set ℝ} (hJ : IsOpen J) (hJc : J.OrdConnected)
    {Ψ : ℝ → Conf n → ℂ} (hΨ : C3On J Ψ) (h0 : ∀ t ∈ J, ∀ x, Ψ t x ≠ 0) :
    ∃ θ : ℝ → Conf n → ℝ, C3On J θ ∧ ∀ t ∈ J, ∀ x, Ψ t x = wave ħ (born Ψ) θ t x := by
  classical
  rcases J.eq_empty_or_nonempty with rfl | ⟨t₀, ht₀⟩
  · exact ⟨fun _ _ => 0, by simp [C3On], by simp⟩
  let D : Set (ℝ × Conf n) := J ×ˢ univ
  have Dopen : IsOpen D := hJ.prod isOpen_univ
  have Dconv : Convex ℝ D := hJc.convex.prod convex_univ
  have Dne : D.Nonempty := ⟨(t₀, 0), ht₀, mem_univ _⟩
  have : ContractibleSpace D := Dconv.contractibleSpace Dne
  have : SimplyConnectedSpace D := SimplyConnectedSpace.ofContractible D
  have : LocallyPathConnectedSpace D := Dopen.locallyPathConnectedSpace
  have hcont : ContinuousOn (fun z : ℝ × Conf n => Ψ z.1 z.2) D := hΨ.continuousOn
  let f : C(D, ℂ) := ⟨fun z => Ψ z.1.1 z.1.2, continuousOn_iff_continuous_domRestrict.1 hcont⟩
  let a₀ : D := ⟨(t₀, 0), ht₀, mem_univ _⟩
  have hf0 : ∀ a : D, f a ≠ 0 := fun a => h0 _ a.2.1 _
  obtain ⟨L, ⟨_, hL⟩, _⟩ := Complex.isCoveringMapOn_exp.existsUnique_continuousMap_lifts f
    (a₀ := a₀) (e₀ := Complex.log (f a₀)) (Complex.exp_log (hf0 a₀)) (fun a => by simpa using hf0 a)
  have hLe : ∀ a : D, Complex.exp (L a) = Ψ a.1.1 a.1.2 := fun a => congrFun hL a
  let G : ℝ × Conf n → ℂ := fun z => if h : z ∈ D then L ⟨z, h⟩ else 0
  have hG : ∀ a : D, G a.1 = L a := fun a => by simp only [G]; rw [dif_pos a.2]
  have hGc : ContinuousOn G D := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : D.domRestrict G = L := funext fun a => hG a
    rw [this]; exact L.continuous
  have hGe : ∀ z ∈ D, Complex.exp (G z) = Ψ z.1 z.2 := fun z hz => by
    rw [hG ⟨z, hz⟩]; exact hLe ⟨z, hz⟩
  have hGs : ∀ z ∈ D, ContDiffAt ℝ 3 G z := by
    intro z hz
    have hΨz : Ψ z.1 z.2 ≠ 0 := h0 _ hz.1 _
    have hev : G =ᶠ[nhds z] fun w => G z + Complex.log (Ψ w.1 w.2 / Ψ z.1 z.2) := by
      have h1 : ContinuousAt G z := hGc.continuousAt (Dopen.mem_nhds hz)
      have h2 : ∀ᶠ w in nhds z, ‖G w - G z‖ < 1 := by
        have := (h1.sub (continuousAt_const (y := G z))).norm
        have h3 := this.eventually_lt (continuousAt_const (y := (1 : ℝ))) (by simp)
        simpa using h3
      filter_upwards [h2, Dopen.mem_nhds hz] with w hw hwD
      have h4 : |(G w - G z).im| < 1 := (Complex.abs_im_le_norm _).trans_lt hw
      have h5 := abs_lt.1 h4
      have hpi := Real.pi_gt_three
      rw [← hGe w hwD, ← hGe z hz, ← Complex.exp_sub, Complex.log_exp (by linarith) (by linarith)]
      ring
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have h6 : ContDiffAt ℝ 3 (fun w : ℝ × Conf n => Ψ w.1 w.2 / Ψ z.1 z.2) z :=
      (ContDiffOn.contDiffAt hΨ (Dopen.mem_nhds hz)).div_const _
    have h7 : ContDiffAt ℝ 3 Complex.log (Ψ z.1 z.2 / Ψ z.1 z.2) := by
      rw [div_self hΨz]
      exact (Complex.contDiffAt_log Complex.one_mem_slitPlane).restrict_scalars ℝ
    have h8 : ContDiffAt ℝ 3 (fun w : ℝ × Conf n => Complex.log (Ψ w.1 w.2 / Ψ z.1 z.2)) z :=
      ContDiffAt.comp (g := Complex.log) z h7 h6
    exact contDiffAt_const.add h8
  refine ⟨fun t x => ħ * (G (t, x)).im, ?_, ?_⟩
  · intro z hz
    have h1 : ContDiffAt ℝ 3 (fun w => (G w).im) z :=
      Complex.imCLM.contDiff.contDiffAt.comp z (hGs z hz)
    exact (contDiffAt_const.mul h1).contDiffWithinAt
  · intro t ht x
    have hz : ((t, x) : ℝ × Conf n) ∈ D := ⟨ht, mem_univ _⟩
    have h1 : Ψ t x = Complex.exp (G (t, x)) := (hGe _ hz).symm
    unfold wave born
    rw [Real.sqrt_sq (norm_nonneg _), h1, Complex.norm_exp]
    have h2 : ħ * (G (t, x)).im / ħ = (G (t, x)).im := by field_simp
    rw [h2, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp

end polar

section final
variable {n : ℕ}

/-- `∂_t θ + |∇θ|²/2` -/
noncomputable def KK (θ : ℝ → Conf n → ℝ) (t : ℝ) (y : Conf n) : ℝ :=
  deriv (fun s => θ s y) t + ‖∇ (θ t) y‖ ^ 2 / 2

lemma KK_contDiff {J : Set ℝ} (hJ : IsOpen J) {θ : ℝ → Conf n → ℝ} (hθ : C3On J θ) {t : ℝ}
    (ht : t ∈ J) : ContDiff ℝ 1 (KK θ t) := by
  have θs := c3_slice hJ hθ ht
  have h1 : ∀ i, ContDiff ℝ 1 (pd i (θ t)) := fun i =>
    (show ContDiff ℝ 2 (pd i (θ t)) by
      exact_mod_cast pd_contDiff (k := 2) (by exact_mod_cast θs) i).of_le (by norm_num)
  have h2 : KK θ t = fun y => deriv (fun s => θ s y) t + (∑ i, pd i (θ t) y ^ 2) / 2 := by
    funext y; rw [KK, norm_grad_sq]
  rw [h2]
  exact (c3_timeDeriv hJ hθ ht).add ((ContDiff.sum fun i _ => (h1 i).pow 2).div_const 2)

lemma grad_add_zero {f g : Conf n → ℝ} {x : Conf n} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) : ∇ (fun y => f y + g y) x = ∇ f x + ∇ g x := by
  unfold gradient
  rw [fderiv_fun_add hf hg, map_add]

/-- If `∇ φ = - ∇ K` then `φ + K` is constant. -/
lemma const_of_grad {φ K : Conf n → ℝ} (hφ : ContDiff ℝ 1 φ) (hK : ContDiff ℝ 1 K)
    (h : ∀ x, -∇ K x = ∇ φ x) : ∃ c : ℝ, ∀ x, φ x + K x = c := by
  have h1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have h2 : Differentiable ℝ K := hK.differentiable (by norm_num)
  refine ⟨φ 0 + K 0, fun x => ?_⟩
  refine gradient_eq_zero_const (f := fun y => φ y + K y) (h1.add h2) (fun y => ?_) x 0
  rw [grad_add_zero (h1 y) (h2 y), ← h y]; simp

lemma grad_of_const {φ K : Conf n → ℝ} (c : ℝ) (h : ∀ x, φ x = -K x + c) (x : Conf n) :
    -∇ K x = ∇ φ x := by
  rw [show φ = fun y => -K y + c from funext h]
  unfold gradient
  rw [fderiv_add_const, fderiv_fun_neg, map_neg]

/-- Madelung: the Schrödinger equation is the Hamilton-Jacobi plus the continuity equation. -/
lemma schro_iff {ħ : ℝ} (hħ : 0 < ħ) {J : Set ℝ} (hJ : IsOpen J) {q θ : ℝ → Conf n → ℝ}
    (hq : C3On J q) (hθ : C3On J θ) (hq0 : ∀ t ∈ J, ∀ x, 0 < q t x) (W : ℝ → Conf n → ℝ) :
    SolvesSchrodinger ħ J W (wave ħ q θ) ↔
      (∀ t ∈ J, ∀ x, KK θ t x + W t x + ħ ^ 2 * quantumPotential (q t) leb x = 0) ∧
        ContinuityEq J q θ := by
  constructor
  · intro h
    exact ⟨fun t ht x => ((core hħ hJ hq hθ hq0 ht x (W t x)).1 (h t ht x)).1,
      fun t ht x => ((core hħ hJ hq hθ hq0 ht x (W t x)).1 (h t ht x)).2⟩
  · rintro ⟨h1, h2⟩ t ht x
    exact (core hħ hJ hq hθ hq0 ht x (W t x)).2 ⟨h1 t ht x, h2 t ht x⟩

/-- Newton plus the relation between energy and potential gives the Schrödinger equation. -/
lemma newton_to_schro {ħ : ℝ} (hħ : 0 < ħ) {J : Set ℝ} (hJ : IsOpen J) {q θ : ℝ → Conf n → ℝ}
    (hq : C3On J q) (hθ : C3On J θ) (hreg : ∀ t ∈ J, IsRegularDensity (q t))
    (W : ℝ → Conf n → ℝ) (hW : ∀ t ∈ J, ContDiff ℝ 1 (W t)) (U : ℝ → (Conf n → ℝ) → ℝ)
    (hrel : ∀ t ∈ J, IsFirstVariation (fun p => U t p - ħ ^ 2 * fisherInfo p leb) (q t) (W t))
    (hN : NewtonEq J U q θ) :
    ∃ c : ℝ → ℝ, SolvesSchrodinger ħ J (fun t x => W t x + c t) (wave ħ q θ) := by
  have key : ∀ t ∈ J, ∃ c : ℝ, ∀ x,
      KK θ t x + (W t x + c) + ħ ^ 2 * quantumPotential (q t) leb x = 0 := by
    intro t ht
    have hr := hreg t ht
    have hQ := qp_contDiff hr.smooth hr.pos leb_contDiff leb_pos
    obtain ⟨φ, hφ1, hφ2, hφ3⟩ := hN.2 t ht
    obtain ⟨c1, hc1⟩ := const_of_grad hφ1 (KK_contDiff hJ hθ ht) hφ3
    have hv := fv_add (hW t ht).continuous (hQ.continuous.const_mul (ħ ^ 2)) (hrel t ht)
      (fv_const_mul (ħ ^ 2) (fisher_var hr.smooth hr.pos leb_contDiff leb_pos hr.finite))
    have hv' : IsFirstVariation (U t) (q t)
        (fun x => W t x + ħ ^ 2 * quantumPotential (q t) leb x) := by
      have e : (fun r => U t r - ħ ^ 2 * fisherInfo r leb + ħ ^ 2 * fisherInfo r leb) = U t := by
        funext r; ring
      rwa [e] at hv
    obtain ⟨c2, hc2⟩ := fv_unique hφ1.continuous
      ((hW t ht).continuous.add (hQ.continuous.const_mul (ħ ^ 2))) hφ2 hv'
    refine ⟨c2 - c1, fun x => ?_⟩
    have a1 := hc1 x
    have a2 := hc2 x
    simp only [Pi.add_apply] at a2
    linarith
  choose! c hc using key
  exact ⟨c, (schro_iff hħ hJ hq hθ (fun t ht => (hreg t ht).pos) _).2 ⟨hc, hN.1⟩⟩

/-- The Schrödinger equation whose densities feel the force `- a_t grad^OW I(·|m_t)`. -/
lemma fisher_case {ħ : ℝ} (hħ : 0 < ħ) {J : Set ℝ} (hJ : IsOpen J) (m : ℝ → Conf n → ℝ)
    (a : ℝ → ℝ) (q θ : ℝ → Conf n → ℝ) (hm : ∀ t ∈ J, ContDiff ℝ 3 (m t) ∧ ∀ x, 0 < m t x)
    (hq : C3On J q) (hθ : C3On J θ)
    (hreg : ∀ t ∈ J, IsRegularDensity (q t) ∧ FiniteFisher (q t) (m t)) :
    NewtonEq J (fun t p => a t * fisherInfo p (m t)) q θ ↔
      ∃ c : ℝ → ℝ, SolvesSchrodinger ħ J
        (fun t x => a t * quantumPotential (q t) (m t) x - ħ ^ 2 * quantumPotential (q t) leb x
          + c t) (wave ħ q θ) := by
  have hQ : ∀ t ∈ J, ContDiff ℝ 1 (quantumPotential (q t) leb) := fun t ht =>
    qp_contDiff (hreg t ht).1.smooth (hreg t ht).1.pos leb_contDiff leb_pos
  have hQm : ∀ t ∈ J, ContDiff ℝ 1 (quantumPotential (q t) (m t)) := fun t ht =>
    qp_contDiff (hreg t ht).1.smooth (hreg t ht).1.pos (hm t ht).1 (hm t ht).2
  have hvm : ∀ t ∈ J, IsFirstVariation (fun p => a t * fisherInfo p (m t)) (q t)
      (fun x => a t * quantumPotential (q t) (m t) x) := fun t ht =>
    fv_const_mul (a t) (fisher_var (hreg t ht).1.smooth (hreg t ht).1.pos (hm t ht).1 (hm t ht).2
      (hreg t ht).2)
  constructor
  · intro hN
    refine newton_to_schro hħ hJ hq hθ (fun t ht => (hreg t ht).1)
      (fun t x => a t * quantumPotential (q t) (m t) x - ħ ^ 2 * quantumPotential (q t) leb x)
      (fun t ht => (contDiff_const.mul (hQm t ht)).sub (contDiff_const.mul (hQ t ht))) _ ?_ hN
    intro t ht
    have hv := fv_add ((hQm t ht).continuous.const_mul (a t))
      ((hQ t ht).continuous.const_mul (-ħ ^ 2)) (hvm t ht)
      (fv_const_mul (-ħ ^ 2) (fisher_var (hreg t ht).1.smooth (hreg t ht).1.pos leb_contDiff
        leb_pos (hreg t ht).1.finite))
    have e1 : (fun r => a t * fisherInfo r (m t) + -ħ ^ 2 * fisherInfo r leb)
        = fun r => a t * fisherInfo r (m t) - ħ ^ 2 * fisherInfo r leb := by funext r; ring
    have e2 : (fun x => a t * quantumPotential (q t) (m t) x
          + -ħ ^ 2 * quantumPotential (q t) leb x)
        = fun x => a t * quantumPotential (q t) (m t) x - ħ ^ 2 * quantumPotential (q t) leb x := by
      funext x; ring
    rwa [e1, e2] at hv
  · rintro ⟨c, hc⟩
    obtain ⟨h1, h2⟩ := (schro_iff hħ hJ hq hθ (fun t ht => (hreg t ht).1.pos) _).1 hc
    refine ⟨h2, fun t ht => ⟨fun x => a t * quantumPotential (q t) (m t) x,
      contDiff_const.mul (hQm t ht), hvm t ht, ?_⟩⟩
    refine grad_of_const (K := KK θ t) (-c t) fun x => ?_
    have := h1 t ht x
    linarith

lemma schro_congr {ħ : ℝ} {J : Set ℝ} (hJ : IsOpen J) {W : ℝ → Conf n → ℝ}
    {Ψ Φ : ℝ → Conf n → ℂ} (h : ∀ t ∈ J, ∀ x, Ψ t x = Φ t x) (hs : SolvesSchrodinger ħ J W Ψ) :
    SolvesSchrodinger ħ J W Φ := by
  intro t ht x
  have h1 : (fun s => Φ s x) =ᶠ[nhds t] fun s => Ψ s x :=
    Filter.eventually_of_mem (hJ.mem_nhds ht) fun s hs => (h s hs x).symm
  have h2 : Φ t = Ψ t := funext fun y => (h t ht y).symm
  rw [h1.deriv_eq, h2]
  exact hs t ht x

lemma born_c3 {J : Set ℝ} {Ψ : ℝ → Conf n → ℂ} (h : C3On J Ψ) : C3On J (born Ψ) := by
  have h1 : ContDiffOn ℝ 3 (fun z : ℝ × Conf n => Ψ z.1 z.2) (J ×ˢ univ) := h
  exact h1.norm_sq ℝ

end final

end OMA.S_arxiv_2503_01537_c2

open OMA.S_arxiv_2503_01537_c2 MeasureTheory Set
open scoped Gradient InnerProductSpace ContDiff Laplacian

theorem OMA.solution : type_of% @OMA.S_arxiv_2503_01537_c2.main := by
  intro n ħ hħ J hJ hJc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro V Ψ hΨ hreg hV hS
    have hne : ∀ t ∈ J, ∀ x, Ψ t x ≠ 0 := by
      intro t ht x h0
      have := (hreg t ht).pos x
      simp [born, h0] at this
    obtain ⟨θ, hθ, hw⟩ := polar hħ hJ hJc hΨ hne
    have hq := born_c3 hΨ
    obtain ⟨h1, h2⟩ := (schro_iff hħ hJ hq hθ (fun t ht => (hreg t ht).pos) _).1
      (schro_congr hJ hw hS)
    refine ⟨θ, hθ, hw, h2, fun U => ⟨fun hN t ht => ?_, fun hrel => ⟨h2, fun t ht => ?_⟩⟩⟩
    · have hr := hreg t ht
      have hQ := qp_contDiff hr.smooth hr.pos leb_contDiff leb_pos
      obtain ⟨φ, hφ1, hφ2, hφ3⟩ := hN.2 t ht
      obtain ⟨c1, hc1⟩ := const_of_grad hφ1 (KK_contDiff hJ hθ ht) hφ3
      have hv := fv_add_const (φ := fun x => φ x + -ħ ^ 2 * quantumPotential (born Ψ t) leb x)
        (-c1) (hφ1.continuous.add (hQ.continuous.const_mul (-ħ ^ 2)))
        (fv_add hφ1.continuous (hQ.continuous.const_mul (-ħ ^ 2)) hφ2
          (fv_const_mul (-ħ ^ 2) (fisher_var hr.smooth hr.pos leb_contDiff leb_pos hr.finite)))
      have e1 : (fun r => U t r + -ħ ^ 2 * fisherInfo r leb)
          = fun r => U t r - ħ ^ 2 * fisherInfo r leb := by funext r; ring
      have e2 : (fun x => φ x + -ħ ^ 2 * quantumPotential (born Ψ t) leb x + -c1)
          = V t (born Ψ t) := by
        funext x
        have a1 := hc1 x
        have a2 := h1 t ht x
        linarith
      rwa [e1, e2] at hv
    · have hr := hreg t ht
      have hQ := qp_contDiff hr.smooth hr.pos leb_contDiff leb_pos
      have hv := fv_add (hV t ht).continuous (hQ.continuous.const_mul (ħ ^ 2)) (hrel t ht)
        (fv_const_mul (ħ ^ 2) (fisher_var hr.smooth hr.pos leb_contDiff leb_pos hr.finite))
      have e : (fun r => U t r - ħ ^ 2 * fisherInfo r leb + ħ ^ 2 * fisherInfo r leb) = U t := by
        funext r; ring
      rw [e] at hv
      refine ⟨_, (hV t ht).add (contDiff_const.mul hQ), hv, ?_⟩
      refine grad_of_const (K := KK θ t) 0 fun x => ?_
      have := h1 t ht x
      linarith
  · intro V U q θ hq hθ hreg hV hrel hN
    exact newton_to_schro hħ hJ hq hθ hreg (fun t => V t (q t)) hV U hrel hN
  · intro q θ hq hθ hreg
    have h := fisher_case hħ hJ (fun _ => leb) (fun _ => 1) q θ
      (fun _ _ => ⟨leb_contDiff, leb_pos⟩) hq hθ (fun t ht => ⟨hreg t ht, (hreg t ht).finite⟩)
    have e : ∀ c : ℝ → ℝ, (fun t x => 1 * quantumPotential (q t) leb x
          - ħ ^ 2 * quantumPotential (q t) leb x + c t)
        = fun (t : ℝ) (x : Conf n) => (1 - ħ ^ 2) * quantumPotential (q t) leb x + c t := by
      intro c; funext t x; ring
    simp only [one_mul] at h e
    simp only [e] at h
    exact h
  · intro m a q θ hm hq hθ hreg
    exact fisher_case hħ hJ m a q θ hm hq hθ hreg

