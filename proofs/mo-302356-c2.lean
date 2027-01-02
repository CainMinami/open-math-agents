import OMAStatements.S_mo_302356_c2
import Mathlib

namespace PfMO302356
open OMA.S_mo_302356_c2
open scoped SchwartzMap FourierTransform ContDiff

lemma gpos (ξ : ℝ) : 0 < 1 + (2 * Real.pi * ξ) ^ 2 := by positivity

open Polynomial in
lemma iter (k : ℕ) : ∃ p : ℝ[X], p.natDegree ≤ k ∧
    iteratedDeriv k m = fun ξ => p.eval ξ * (1 + (2 * Real.pi * ξ) ^ 2) ^ (-(1 / 2) - k : ℝ) := by
  induction k with
  | zero => exact ⟨1, by simp, by ext ξ; simp [m]⟩
  | succ k ih =>
    obtain ⟨p, hp, h⟩ := ih
    set s : ℝ := -(1 / 2) - k with hs
    refine ⟨derivative p * (1 + C ((2 * Real.pi) ^ 2) * X ^ 2) +
      C (s * (2 * (2 * Real.pi) ^ 2)) * (X * p), ?_, ?_⟩
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · by_cases h0 : p.natDegree = 0
        · rw [natDegree_eq_zero] at h0
          obtain ⟨c, rfl⟩ := h0
          simp
        · have h1 := natDegree_derivative_lt h0
          have h2 : (1 + C ((2 * Real.pi) ^ 2) * X ^ 2 : ℝ[X]).natDegree ≤ 2 := by compute_degree
          have := natDegree_mul_le (p := derivative p) (q := 1 + C ((2 * Real.pi) ^ 2) * X ^ 2)
          omega
      · refine (natDegree_C_mul_le _ _).trans (natDegree_mul_le.trans ?_)
        rw [natDegree_X]; omega
    · rw [iteratedDeriv_succ, h]
      ext ξ
      have h1 : HasDerivAt (fun ξ : ℝ => 1 + (2 * Real.pi * ξ) ^ 2)
          (2 * (2 * Real.pi) ^ 2 * ξ) ξ := by
        have := (((hasDerivAt_id ξ).const_mul (2 * Real.pi)).pow 2).const_add 1
        refine this.congr_deriv ?_
        simp; ring
      have h2 := (p.hasDerivAt ξ).mul (h1.rpow_const (p := s) (Or.inl (gpos ξ).ne'))
      refine h2.deriv.trans ?_
      have h3 : (1 + (2 * Real.pi * ξ) ^ 2) ^ s =
          (1 + (2 * Real.pi * ξ) ^ 2) ^ (s - 1) * (1 + (2 * Real.pi * ξ) ^ 2) := by
        rw [← Real.rpow_add_one (gpos ξ).ne']; congr 1; ring
      have h4 : (-(1 / 2) - ((k + 1 : ℕ) : ℝ) : ℝ) = s - 1 := by rw [hs]; push_cast; ring
      rw [h4, h3]
      simp only [eval_add, eval_mul, eval_one, eval_C, eval_pow, eval_X]
      ring

open Polynomial in
lemma symb (k : ℕ) : ∃ C : ℝ, ∀ ξ : ℝ,
    |iteratedDeriv k m ξ| ≤ C * (1 + |ξ|) ^ (-(1 + k) : ℝ) := by
  obtain ⟨p, hp, h⟩ := iter k
  refine ⟨(∑ i ∈ Finset.range (k + 1), |p.coeff i|) * (1 / 2 : ℝ) ^ (-(1 / 2) - k : ℝ), fun ξ => ?_⟩
  rw [h]
  have hx : 0 < 1 + |ξ| := by positivity
  have h1 : |p.eval ξ| ≤ (∑ i ∈ Finset.range (k + 1), |p.coeff i|) * (1 + |ξ|) ^ (k : ℝ) := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    rw [abs_mul, abs_pow, Real.rpow_natCast]
    have hi' : i ≤ k := by simpa [Nat.lt_succ_iff] using hi
    have : |ξ| ^ i ≤ (1 + |ξ|) ^ k :=
      (pow_le_pow_left₀ (abs_nonneg _) (by linarith) i).trans
        (pow_le_pow_right₀ (by linarith [abs_nonneg ξ]) hi')
    exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
  have h2 : (1 / 2 : ℝ) * (1 + |ξ|) ^ (2 : ℝ) ≤ 1 + (2 * Real.pi * ξ) ^ 2 := by
    rw [Real.rpow_two]
    have hpi := Real.pi_gt_three
    have e : (2 * Real.pi * ξ) ^ 2 = (2 * Real.pi) ^ 2 * |ξ| ^ 2 := by rw [mul_pow, sq_abs]
    rw [e]
    have : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith
    nlinarith [sq_nonneg (1 - |ξ|), sq_nonneg |ξ|, mul_le_mul_of_nonneg_right this (sq_nonneg |ξ|)]
  have hk : (-(1 / 2) - k : ℝ) ≤ 0 := by
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have h3 : (1 + (2 * Real.pi * ξ) ^ 2) ^ (-(1 / 2) - k : ℝ) ≤
      (1 / 2 : ℝ) ^ (-(1 / 2) - k : ℝ) * (1 + |ξ|) ^ (-1 - 2 * k : ℝ) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) h2 hk).trans (le_of_eq ?_)
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hx.le]
    congr 2; ring
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos (gpos ξ) _)]
  refine (mul_le_mul h1 h3 (Real.rpow_nonneg (gpos ξ).le _) (by positivity)).trans (le_of_eq ?_)
  have h4 : (1 + |ξ|) ^ (-(1 + k) : ℝ) = (1 + |ξ|) ^ (k : ℝ) * (1 + |ξ|) ^ (-1 - 2 * k : ℝ) := by
    rw [← Real.rpow_add hx]; congr 1; ring
  rw [h4]; ring

lemma m_temp : (fun ξ : ℝ => (m ξ : ℂ)).HasTemperateGrowth := by
  have h1 : (fun ξ : ℝ => ((1 + ‖ξ‖ ^ 2) ^ (-(1 / 2) : ℝ) : ℝ)).HasTemperateGrowth :=
    Function.hasTemperateGrowth_one_add_norm_sq_rpow ℝ _
  have h2 : m = (fun ξ : ℝ => ((1 + ‖ξ‖ ^ 2) ^ (-(1 / 2) : ℝ) : ℝ)) ∘
      (((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ : ℝ →L[ℝ] ℝ)) := by
    ext ξ; simp only [m, Function.comp, Real.norm_eq_abs, sq_abs]; simp
  have h3 : m.HasTemperateGrowth := by
    rw [h2]; exact h1.comp (ContinuousLinearMap.hasTemperateGrowth _)
  exact (Complex.ofRealCLM.hasTemperateGrowth).comp h3

lemma FP (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) : 𝓕 (P f) ξ = (m ξ : ℂ) * 𝓕 f ξ := by
  rw [P, SchwartzMap.fourierMultiplierCLM_apply, FourierTransform.fourier_fourierInv_eq,
    SchwartzMap.smulLeftCLM_apply_apply m_temp, smul_eq_mul]

lemma FD (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    𝓕 (SchwartzMap.derivCLM ℂ ℂ f) ξ = (2 * Real.pi * Complex.I * ξ) * 𝓕 f ξ := by
  have h1 : (SchwartzMap.derivCLM ℂ ℂ f : ℝ → ℂ) = deriv f := by
    ext x; exact SchwartzMap.derivCLM_apply ℂ f x
  rw [SchwartzMap.fourier_coe, h1, Real.fourier_deriv f.integrable f.differentiable
    (h1 ▸ (SchwartzMap.derivCLM ℂ ℂ f).integrable)]
  rfl

lemma FL (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) : 𝓕 (L f) ξ = ((1 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ) * 𝓕 f ξ := by
  have : 𝓕 (L f) = 𝓕 f - 𝓕 (SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ f)) :=
    map_sub (FourierTransform.fourierCLM ℂ 𝓢(ℝ, ℂ)) _ _
  rw [this, SchwartzMap.sub_apply, FD, FD]
  push_cast
  linear_combination (-(2 * Real.pi * ξ) ^ 2 * 𝓕 f ξ : ℂ) * Complex.I_sq

lemma Finj {f g : 𝓢(ℝ, ℂ)} (h : ∀ ξ, 𝓕 f ξ = 𝓕 g ξ) : f = g := by
  have h1 : 𝓕 f = 𝓕 g := SchwartzMap.ext h
  have h2 := congrArg (fun u : 𝓢(ℝ, ℂ) => (𝓕⁻ u : 𝓢(ℝ, ℂ))) h1
  simpa using h2

lemma mm (ξ : ℝ) : (1 + (2 * Real.pi * ξ) ^ 2) * (m ξ * m ξ) = 1 := by
  rw [m, ← Real.rpow_add (gpos ξ)]
  norm_num
  rw [Real.rpow_neg_one, mul_inv_cancel₀ (gpos ξ).ne']

lemma LPP (f : 𝓢(ℝ, ℂ)) : L (P (P f)) = f ∧ P (P (L f)) = f := by
  have h : ∀ ξ, (((1 + (2 * Real.pi * ξ) ^ 2 : ℝ) : ℂ)) * (m ξ * m ξ) = 1 := fun ξ => by
    exact_mod_cast mm ξ
  constructor
  · apply Finj; intro ξ
    rw [FL, FP, FP]; linear_combination (𝓕 f ξ) * h ξ
  · apply Finj; intro ξ
    rw [FP, FP, FL]; linear_combination (𝓕 f ξ) * h ξ

lemma sym (f g : 𝓢(ℝ, ℂ)) : ∫ x, inner ℂ (P f x) (g x) = ∫ x, inner ℂ (f x) (P g x) := by
  rw [← SchwartzMap.integral_inner_fourier_fourier (P f) g,
    ← SchwartzMap.integral_inner_fourier_fourier f (P g)]
  congr 1; ext ξ
  rw [FP, FP]
  simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  ring

lemma posi (f : 𝓢(ℝ, ℂ)) : 0 ≤ (∫ x, inner ℂ (f x) (P f x)).re := by
  rw [← SchwartzMap.integral_inner_fourier_fourier]
  have : ∀ ξ, inner ℂ (𝓕 f ξ) (𝓕 (P f) ξ) = ((m ξ * ‖𝓕 f ξ‖ ^ 2 : ℝ) : ℂ) := by
    intro ξ
    rw [FP, RCLike.inner_apply, mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    push_cast; rfl
  simp_rw [this]
  rw [integral_complex_ofReal, Complex.ofReal_re]
  apply MeasureTheory.integral_nonneg
  intro ξ
  exact mul_nonneg (Real.rpow_nonneg (gpos ξ).le _) (by positivity)

lemma int_zero (h : 𝓢(ℝ, ℂ)) (hc : HasCompactSupport h) :
    ∫ x, L h x * (Real.exp x : ℂ) = 0 := by
  set h1 := SchwartzMap.derivCLM ℂ ℂ h with e1
  set h2 := SchwartzMap.derivCLM ℂ ℂ h1 with e2
  have d : ∀ (f : 𝓢(ℝ, ℂ)) x, HasDerivAt f (SchwartzMap.derivCLM ℂ ℂ f x) x := fun f x => by
    rw [SchwartzMap.derivCLM_apply]; exact f.differentiableAt.hasDerivAt
  have cs : ∀ (f : 𝓢(ℝ, ℂ)), HasCompactSupport f →
      HasCompactSupport (SchwartzMap.derivCLM ℂ ℂ f) := fun f hf => by
    have : (SchwartzMap.derivCLM ℂ ℂ f : ℝ → ℂ) = deriv f := by
      ext x; exact SchwartzMap.derivCLM_apply ℂ f x
    rw [this]; exact hf.deriv
  have hexp : Continuous fun x : ℝ => (Real.exp x : ℂ) :=
    Complex.continuous_ofReal.comp Real.continuous_exp
  have c1 := cs h hc
  have c2 := cs h1 c1
  refine MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable
    (f := fun x => (h x - h1 x) * (Real.exp x : ℂ)) (fun x => ?_) ?_ ?_
  · have := ((d h x).sub (d h1 x)).mul (Real.hasDerivAt_exp x).ofReal_comp
    refine this.congr_deriv ?_
    change _ = (h x - h2 x) * (Real.exp x : ℂ)
    simp only [Pi.sub_apply]
    ring
  · exact ((h.continuous.sub h2.continuous).mul hexp).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (hc.sub c2))
  · exact ((h.continuous.sub h1.continuous).mul hexp).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right (hc.sub c1))

lemma notcs : ∃ f : 𝓢(ℝ, ℂ), HasCompactSupport f ∧ ¬ HasCompactSupport (P f) := by
  by_contra hcon
  push Not at hcon
  let b : ContDiffBump (0 : ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hb : HasCompactSupport (fun x => (b x : ℂ)) :=
    b.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) (by simp)
  let f : 𝓢(ℝ, ℂ) := hb.toSchwartzMap (Complex.ofRealCLM.contDiff.comp b.contDiff)
  have hf : ∀ x, f x = (b x : ℂ) := fun _ => rfl
  have hfc : HasCompactSupport f := hb
  have h1 := int_zero (P (P f)) (hcon _ (hcon f hfc))
  rw [(LPP f).1] at h1
  have h2 : ∀ x, f x * (Real.exp x : ℂ) = ((b x * Real.exp x : ℝ) : ℂ) := fun x => by
    rw [hf]; push_cast; rfl
  simp_rw [h2] at h1
  rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at h1
  have h3 : 0 < ∫ x, b x * Real.exp x := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := 0)
      (b.continuous.mul Real.continuous_exp) (HasCompactSupport.mul_right b.hasCompactSupport)
      (fun x => mul_nonneg b.nonneg (Real.exp_pos x).le) ?_
    have : b 0 = 1 := b.one_of_mem_closedBall (Metric.mem_closedBall_self (by norm_num))
    rw [this]; simp
  exact h3.ne' h1

end PfMO302356

open PfMO302356 in
theorem OMA.solution : type_of% @OMA.S_mo_302356_c2.main :=
  ⟨symb, FP, LPP, sym, posi, notcs⟩
