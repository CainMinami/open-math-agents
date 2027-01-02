import OMAStatements.S_arxiv_2002_01790_c2
import Mathlib

namespace P2002_01790
open OMA.S_arxiv_2002_01790_c2 MeasureTheory ProbabilityTheory

instance (n : ℕ) : IsProbabilityMeasure (gauss n) := by unfold gauss; infer_instance

/-! ### One dimensional integrals -/

lemma gauss1_lin (c : ℝ) : Integrable (fun x : ℝ => Real.exp (c * x)) (gaussianReal 0 1) ∧
    ∫ x, Real.exp (c * x) ∂(gaussianReal 0 1) = Real.exp (c ^ 2 / 2) := by
  refine ⟨integrable_exp_mul_gaussianReal c, ?_⟩
  have h := congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) c
  simp only [mgf, id] at h
  rw [h]; congr 1; simp

lemma gauss1_sq (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 1 / 4) :
    Integrable (fun x : ℝ => Real.exp (s * x ^ 2)) (gaussianReal 0 1) ∧
    ∫ x, Real.exp (s * x ^ 2) ∂(gaussianReal 0 1) ≤ Real.exp (2 * s) := by
  have hpi := Real.pi_pos
  have hval : ∫ x, Real.exp (s * x ^ 2) ∂(gaussianReal 0 1) = (√(2 * Real.pi))⁻¹ * √(Real.pi / (1 / 2 - s)) := by
    rw [integral_gaussianReal_eq_integral_smul one_ne_zero, ← integral_gaussian, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero, smul_eq_mul]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hpos : 0 < (√(2 * Real.pi))⁻¹ * √(Real.pi / (1 / 2 - s)) := by
    have : 0 < 1 / 2 - s := by linarith
    positivity
  refine ⟨?_, ?_⟩
  · by_contra h
    rw [integral_undef h] at hval
    exact hpos.ne hval
  · rw [hval]
    have h2 : 0 < 1 / 2 - s := by linarith
    have h3 : 0 < 1 - 2 * s := by linarith
    have h4 : (√(2 * Real.pi))⁻¹ * √(Real.pi / (1 / 2 - s)) = √(1 / (1 - 2 * s)) := by
      rw [← Real.sqrt_inv, ← Real.sqrt_mul (by positivity)]
      congr 1; field_simp
    rw [h4, Real.sqrt_le_left (Real.exp_pos _).le, ← Real.exp_nat_mul]
    have h5 : 1 / (1 - 2 * s) ≤ 4 * s + 1 := by
      rw [div_le_iff₀ h3]; nlinarith
    refine h5.trans ((Real.add_one_le_exp _).trans (le_of_eq ?_))
    congr 1; push_cast; ring

/-! ### Diagonalization -/

abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The linear map with matrix `a`. -/
noncomputable def L {n : ℕ} (a : Fin n → Fin n → ℝ) : E n →ₗ[ℝ] E n := Matrix.toEuclideanLin (Matrix.of a)

lemma L_apply {n : ℕ} (a : Fin n → Fin n → ℝ) (v : E n) (i : Fin n) : L a v i = ∑ j, a i j * v j := by
  simp [L, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]

lemma diag {n : ℕ} (a : Fin n → Fin n → ℝ) : ∃ b : OrthonormalBasis (Fin n) ℝ (E n),
    ∀ i j, i ≠ j → inner ℝ (L a (b i)) (L a (b j)) = (0 : ℝ) := by
  have hT := LinearMap.isSymmetric_adjoint_mul_self (L a)
  have hn : Module.finrank ℝ (E n) = n := by simp
  refine ⟨hT.eigenvectorBasis hn, fun i j hij => ?_⟩
  have h1 := hT.apply_eigenvectorBasis hn j
  rw [← LinearMap.adjoint_inner_right, ← Module.End.mul_apply, h1, inner_smul_right,
    (hT.eigenvectorBasis hn).orthonormal.2 hij, mul_zero]

lemma norm_sum {n : ℕ} (a : Fin n → Fin n → ℝ) (b : OrthonormalBasis (Fin n) ℝ (E n))
    (hb : ∀ i j, i ≠ j → inner ℝ (L a (b i)) (L a (b j)) = (0 : ℝ)) (g : Fin n → ℝ) :
    ‖L a (∑ i, g i • b i)‖ ^ 2 = ∑ i, ‖L a (b i)‖ ^ 2 * g i ^ 2 := by
  rw [map_sum, ← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · rw [map_smul, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
    simp; ring
  · intro j _ hj
    rw [map_smul, map_smul, inner_smul_left, inner_smul_right, hb i j (Ne.symm hj)]; simp
  · simp

lemma hs_sum {n : ℕ} (a : Fin n → Fin n → ℝ) (b : OrthonormalBasis (Fin n) ℝ (E n)) :
    ∑ i, ‖L a (b i)‖ ^ 2 = ∑ i, ∑ j, a i j ^ 2 := by
  have h1 : ∀ v : E n, ‖L a v‖ ^ 2 = ∑ k, ‖inner ℝ (WithLp.toLp 2 (a k) : E n) v‖ ^ 2 := by
    intro v
    rw [EuclideanSpace.real_norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [L_apply, Real.norm_eq_abs, sq_abs]
    congr 1
    simp [PiLp.inner_apply, mul_comm]
  simp only [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [b.sum_sq_norm_inner_left, EuclideanSpace.real_norm_sq_eq]

/-- Rotation invariance of the Gaussian law. -/
lemma rotate {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ (E n)) (f : E n → ENNReal) (hf : Measurable f) :
    ∫⁻ g, f (WithLp.toLp 2 g) ∂(gauss n) = ∫⁻ g, f (∑ i, g i • b i) ∂(gauss n) := by
  have h1 := map_pi_eq_stdGaussian (ι := Fin n)
  rw [stdGaussian_eq_map_pi_orthonormalBasis b] at h1
  unfold gauss
  rw [← lintegral_map (μ := Measure.pi fun _ : Fin n => gaussianReal 0 1) (f := f)
      (g := fun g => ∑ i, g i • b i) hf (by fun_prop), ← h1, lintegral_map hf (by fun_prop)]

/-! ### The exponential moment -/

lemma form_eq {n : ℕ} (a : Fin n → Fin n → ℝ) (x y : Fin n → ℝ) :
    form a x y = ∑ i, L a (WithLp.toLp 2 y) i * x i := by
  unfold form
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [L_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [smul_eq_mul]; ring

lemma form_cont {n : ℕ} (a : Fin n → Fin n → ℝ) :
    Continuous fun z : (Fin n → ℝ) × (Fin n → ℝ) => form a z.1 z.2 := by
  unfold form; fun_prop

lemma exp_moment {n : ℕ} (a : Fin n → Fin n → ℝ) (K t : ℝ)
    (hK : ∀ v : E n, ‖v‖ = 1 → ‖L a v‖ ≤ K) (ht : (t * K) ^ 2 ≤ 1 / 2) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (t * form a z.1 z.2)) ∂((gauss n).prod (gauss n))
      ≤ ENNReal.ofReal (Real.exp (t ^ 2 * ∑ i, ∑ j, a i j ^ 2)) := by
  have hc := form_cont a
  rw [lintegral_prod_symm' _ (by fun_prop)]
  have inner1 : ∀ y : Fin n → ℝ, ∫⁻ x, ENNReal.ofReal (Real.exp (t * form a x y)) ∂(gauss n)
      = ENNReal.ofReal (Real.exp (t ^ 2 / 2 * ‖L a (WithLp.toLp 2 y)‖ ^ 2)) := by
    intro y
    have h1 : ∀ x : Fin n → ℝ, Real.exp (t * form a x y)
        = ∏ i, Real.exp ((t * L a (WithLp.toLp 2 y) i) * x i) := by
      intro x
      rw [form_eq, Finset.mul_sum, Real.exp_sum]
      exact Finset.prod_congr rfl fun i _ => by rw [mul_assoc]
    simp only [h1]
    unfold gauss
    rw [← ofReal_integral_eq_lintegral_ofReal
      (Integrable.fintype_prod (f := fun i x => Real.exp ((t * L a (WithLp.toLp 2 y) i) * x))
        fun i => (gauss1_lin _).1)
      (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)]
    rw [integral_fintype_prod_eq_prod (fun i x => Real.exp ((t * L a (WithLp.toLp 2 y) i) * x))]
    congr 1
    simp only [(gauss1_lin _).2]
    rw [← Real.exp_sum, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [inner1]
  obtain ⟨b, hb⟩ := diag a
  have hLc : Continuous (L a) := LinearMap.continuous_of_finiteDimensional _
  rw [rotate b (fun v => ENNReal.ofReal (Real.exp (t ^ 2 / 2 * ‖L a v‖ ^ 2))) (by fun_prop)]
  have h2 : ∀ g : Fin n → ℝ, Real.exp (t ^ 2 / 2 * ‖L a (∑ i, g i • b i)‖ ^ 2)
      = ∏ i, Real.exp ((t ^ 2 / 2 * ‖L a (b i)‖ ^ 2) * g i ^ 2) := by
    intro g
    rw [norm_sum a b hb, Finset.mul_sum, Real.exp_sum]
    exact Finset.prod_congr rfl fun i _ => by rw [mul_assoc]
  simp only [h2]
  have hs : ∀ i, 0 ≤ t ^ 2 / 2 * ‖L a (b i)‖ ^ 2 ∧ t ^ 2 / 2 * ‖L a (b i)‖ ^ 2 ≤ 1 / 4 := by
    intro i
    refine ⟨by positivity, ?_⟩
    have h3 := pow_le_pow_left₀ (norm_nonneg _) (hK (b i) (b.orthonormal.1 i)) 2
    have h4 := mul_le_mul_of_nonneg_left h3 (sq_nonneg t)
    rw [mul_pow] at ht
    linarith
  unfold gauss
  rw [← ofReal_integral_eq_lintegral_ofReal
    (Integrable.fintype_prod (f := fun i x => Real.exp ((t ^ 2 / 2 * ‖L a (b i)‖ ^ 2) * x ^ 2))
      fun i => (gauss1_sq _ (hs i).1 (hs i).2).1)
    (ae_of_all _ fun x => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)]
  rw [integral_fintype_prod_eq_prod (fun i x => Real.exp ((t ^ 2 / 2 * ‖L a (b i)‖ ^ 2) * x ^ 2))]
  refine ENNReal.ofReal_le_ofReal ?_
  refine (Finset.prod_le_prod (fun i _ => integral_nonneg fun x => (Real.exp_pos _).le)
    fun i _ => (gauss1_sq _ (hs i).1 (hs i).2).2).trans (le_of_eq ?_)
  rw [← Real.exp_sum, ← hs_sum a b, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

lemma exp_moment' {n : ℕ} (a : Fin n → Fin n → ℝ) (K t : ℝ)
    (hK : ∀ v : E n, ‖v‖ = 1 → ‖L a v‖ ≤ K) (ht : (t * K) ^ 2 ≤ 1 / 2) :
    Integrable (fun z => Real.exp (t * form a z.1 z.2)) ((gauss n).prod (gauss n)) ∧
    ∫ z, Real.exp (t * form a z.1 z.2) ∂((gauss n).prod (gauss n))
      ≤ Real.exp (t ^ 2 * ∑ i, ∑ j, a i j ^ 2) := by
  have h := exp_moment a K t hK ht
  have hc := form_cont a
  have hm : AEStronglyMeasurable (fun z : (Fin n → ℝ) × (Fin n → ℝ) => Real.exp (t * form a z.1 z.2))
      ((gauss n).prod (gauss n)) := Continuous.aestronglyMeasurable (by fun_prop)
  have h0 : 0 ≤ᵐ[(gauss n).prod (gauss n)]
      fun z : (Fin n → ℝ) × (Fin n → ℝ) => Real.exp (t * form a z.1 z.2) :=
    ae_of_all _ fun z => (Real.exp_pos _).le
  have hi : Integrable (fun z => Real.exp (t * form a z.1 z.2)) ((gauss n).prod (gauss n)) := by
    refine ⟨hm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal h0]
    exact h.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hi, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi h0] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 h

/-- From exponential moments to the `p`-th moment. -/
lemma moment_le {n : ℕ} (a : Fin n → Fin n → ℝ) (K t p : ℝ) (hp : 1 ≤ p) (ht0 : 0 < t)
    (hK : ∀ v : E n, ‖v‖ = 1 → ‖L a v‖ ≤ K) (ht : (t * K) ^ 2 ≤ 1 / 2)
    (htp : t ^ 2 * ∑ i, ∑ j, a i j ^ 2 ≤ p) : chaosMoment a p ≤ 2 * Real.exp 1 * (p / t) := by
  have hp0 : 0 < p := by linarith
  have h1 := exp_moment' a K t hK ht
  have h2 := exp_moment' a K (-t) hK (by rw [neg_mul, neg_sq]; exact ht)
  have hpt : ∀ u : ℝ, |u| ^ p ≤ (p / t) ^ p * (Real.exp (t * u) + Real.exp (-t * u)) := by
    intro u
    have e1 : |u| ≤ p / t * Real.exp (t * |u| / p) := by
      have := Real.add_one_le_exp (t * |u| / p)
      have h3 : t * |u| / p ≤ Real.exp (t * |u| / p) := by linarith
      calc |u| = p / t * (t * |u| / p) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
    have e2 := Real.rpow_le_rpow (abs_nonneg u) e1 hp0.le
    rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul] at e2
    have e3 : t * |u| / p * p = t * |u| := by field_simp
    rw [e3] at e2
    refine e2.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; linarith [Real.exp_pos (-t * u)]
    · rw [h]
      have : t * -u = -t * u := by ring
      rw [this]; linarith [Real.exp_pos (t * u)]
  have hint : ∫ z, ‖form a z.1 z.2‖ ^ p ∂((gauss n).prod (gauss n)) ≤ (p / t) ^ p * (2 * Real.exp p) := by
    calc _ ≤ ∫ z, (p / t) ^ p * (Real.exp (t * form a z.1 z.2) + Real.exp (-t * form a z.1 z.2))
          ∂((gauss n).prod (gauss n)) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun z => by positivity)
            ((h1.1.add h2.1).const_mul _) (ae_of_all _ fun z => ?_)
          exact hpt _
      _ ≤ _ := by
          rw [integral_const_mul, integral_add h1.1 h2.1]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have e1 := h1.2.trans (Real.exp_le_exp.2 htp)
          have e2 : _ ≤ Real.exp p := h2.2.trans (Real.exp_le_exp.2 (by rw [neg_sq]; exact htp))
          linarith
  unfold chaosMoment
  have h0 : 0 ≤ ∫ z, ‖form a z.1 z.2‖ ^ p ∂((gauss n).prod (gauss n)) := integral_nonneg fun z => by positivity
  refine (Real.rpow_le_rpow h0 hint (by positivity)).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne',
    Real.rpow_one, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul, mul_one_div_cancel hp0.ne']
  have e3 : (2 : ℝ) ^ (1 / p) ≤ 2 := by
    calc (2 : ℝ) ^ (1 / p) ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (by rw [div_le_one hp0]; exact hp)
      _ = 2 := Real.rpow_one 2
  have e4 : 0 < p / t := by positivity
  calc p / t * ((2 : ℝ) ^ (1 / p) * Real.exp 1) ≤ p / t * (2 * Real.exp 1) := by gcongr
    _ = _ := by ring

/-! ### The suprema -/

lemma joint_ge {n : ℕ} (a : Fin n → Fin n → ℝ) : √(∑ i, ∑ j, a i j ^ 2) ≤ termJoint a := by
  set H := √(∑ i, ∑ j, a i j ^ 2) with hH
  have hnn : 0 ≤ ∑ i, ∑ j, a i j ^ 2 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsq : H ^ 2 = ∑ i, ∑ j, a i j ^ 2 := Real.sq_sqrt hnn
  have hbdd : BddAbove {r | ∃ x : Fin n → Fin n → ℝ, ∑ i, ∑ j, x i j ^ 2 ≤ 1 ∧ r = ‖∑ i, ∑ j, x i j • a i j‖} := by
    refine ⟨H ^ 2 + 1, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    rw [hsq, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have h1 : ∀ i, |∑ j, x i j • a i j| ≤ ∑ j, (a i j ^ 2 + x i j ^ 2) := by
      intro i
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [smul_eq_mul, abs_le]
      constructor <;> nlinarith [sq_nonneg (x i j + a i j), sq_nonneg (x i j - a i j), sq_nonneg (x i j), sq_nonneg (a i j)]
    refine (Finset.sum_le_sum fun i _ => h1 i).trans ?_
    simp only [Finset.sum_add_distrib]
    linarith
  have hHnn : 0 ≤ H := Real.sqrt_nonneg _
  rcases hHnn.eq_or_lt with h0 | h0
  · rw [← h0]
    exact le_csSup hbdd ⟨0, by simp, by simp⟩
  · refine le_csSup hbdd ⟨fun i j => a i j / H, ?_, ?_⟩
    · simp only [div_pow, ← Finset.sum_div]
      rw [← hsq, div_self (by positivity)]
    · have h2 : ∑ i, ∑ j, (a i j / H) • a i j = H := by
        have : ∀ i j, (a i j / H) • a i j = a i j ^ 2 / H := fun i j => by rw [smul_eq_mul]; ring
        simp only [this, ← Finset.sum_div]
        rw [← hsq]; field_simp
      rw [h2, Real.norm_of_nonneg h0.le]

lemma split_ge {n : ℕ} (a : Fin n → Fin n → ℝ) (v : E n) (hv : ‖v‖ = 1) : ‖L a v‖ ≤ termSplit a := by
  have hf : ∀ x : E n, ∀ y : E n, form a x y = inner ℝ (L a y) x := by
    intro x y
    rw [form_eq]
    simp [PiLp.inner_apply, mul_comm]
  have hnorm : ∀ x : Fin n → ℝ, ∑ i, x i ^ 2 ≤ 1 → ‖(WithLp.toLp 2 x : E n)‖ ≤ 1 := by
    intro x hx
    have h1 : ‖(WithLp.toLp 2 x : E n)‖ ^ 2 ≤ 1 := by rw [EuclideanSpace.real_norm_sq_eq]; exact hx
    nlinarith [norm_nonneg (WithLp.toLp 2 x : E n)]
  have hbdd : BddAbove {r | ∃ x y : Fin n → ℝ, ∑ i, x i ^ 2 ≤ 1 ∧ ∑ i, y i ^ 2 ≤ 1 ∧ r = ‖form a x y‖} := by
    refine ⟨‖LinearMap.toContinuousLinearMap (L a)‖, ?_⟩
    rintro r ⟨x, y, hx, hy, rfl⟩
    have h1 := hf (WithLp.toLp 2 x) (WithLp.toLp 2 y)
    have h2 : form a x y = inner ℝ (L a (WithLp.toLp 2 y)) (WithLp.toLp 2 x : E n) := h1
    rw [h2]
    refine (norm_inner_le_norm _ _).trans ?_
    have h3 := (LinearMap.toContinuousLinearMap (L a)).le_opNorm (WithLp.toLp 2 y)
    have h4 := hnorm x hx
    have h5 := hnorm y hy
    calc ‖L a (WithLp.toLp 2 y)‖ * ‖(WithLp.toLp 2 x : E n)‖
        ≤ (‖LinearMap.toContinuousLinearMap (L a)‖ * ‖(WithLp.toLp 2 y : E n)‖) * 1 := by
          gcongr; exact h3
      _ ≤ (‖LinearMap.toContinuousLinearMap (L a)‖ * 1) * 1 := by gcongr
      _ = _ := by ring
  have hv2 : ∑ i, (v i) ^ 2 ≤ 1 := by rw [← EuclideanSpace.real_norm_sq_eq, hv]; norm_num
  rcases (norm_nonneg (L a v)).eq_or_lt with h0 | h0
  · rw [← h0]
    exact le_csSup hbdd ⟨0, 0, by simp, by simp, by simp [form]⟩
  · refine le_csSup hbdd ⟨fun i => (‖L a v‖⁻¹ • L a v) i, fun i => v i, ?_, hv2, ?_⟩
    · rw [← EuclideanSpace.real_norm_sq_eq, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']; norm_num
    · have h1 := hf (‖L a v‖⁻¹ • L a v) v
      have h2 : form a (fun i => (‖L a v‖⁻¹ • L a v) i) (fun i => v i) = ‖L a v‖ := by
        refine h1.trans ?_
        rw [inner_smul_right, real_inner_self_eq_norm_sq]; field_simp
      rw [h2, norm_norm]

lemma split_nonneg {n : ℕ} (a : Fin n → Fin n → ℝ) : 0 ≤ termSplit a :=
  Real.sSup_nonneg (by rintro r ⟨x, y, _, _, rfl⟩; exact norm_nonneg _)

lemma two_terms {n : ℕ} (a : Fin n → Fin n → ℝ) (p : ℝ) (hp : 1 ≤ p) :
    chaosMoment a p ≤ 4 * Real.exp 1 * (√p * termJoint a + p * termSplit a) := by
  have hp0 : 0 < p := by linarith
  have hj := joint_ge a
  have hs := split_nonneg a
  set H := √(∑ i, ∑ j, a i j ^ 2) with hH
  have hnn : 0 ≤ ∑ i, ∑ j, a i j ^ 2 := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsq : H ^ 2 = ∑ i, ∑ j, a i j ^ 2 := Real.sq_sqrt hnn
  have hH0 : 0 ≤ H := Real.sqrt_nonneg _
  have hsp : 0 < √p := Real.sqrt_pos.2 hp0
  have hsp2 : √p ^ 2 = p := Real.sq_sqrt hp0.le
  set K := termSplit a with hK
  have hJ0 : 0 ≤ termJoint a := hH0.trans hj
  -- every positive number above the sum is admissible
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have he := Real.exp_pos 1
  set D := √p * H + 2 * p * K + ε / (2 * Real.exp 1) with hD
  have hDpos : 0 < D := by positivity
  have h1 : √p * H ≤ D := by
    have : 0 ≤ 2 * p * K + ε / (2 * Real.exp 1) := by positivity
    linarith
  have h2 : 2 * p * K ≤ D := by
    have : 0 ≤ √p * H + ε / (2 * Real.exp 1) := by positivity
    linarith
  have h3 : p / D * K ≤ 1 / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hDpos]; linarith
  have h4 : (p / D * K) ^ 2 ≤ 1 / 2 := by
    have : 0 ≤ p / D * K := by positivity
    nlinarith
  have h5 : (p / D) ^ 2 * ∑ i, ∑ j, a i j ^ 2 ≤ p := by
    rw [← hsq]
    have h6 : p / D * H ≤ √p := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hDpos]
      calc p * H = √p * (√p * H) := by rw [← mul_assoc, ← sq, hsp2]
        _ ≤ √p * D := mul_le_mul_of_nonneg_left h1 hsp.le
    calc (p / D) ^ 2 * H ^ 2 = (p / D * H) ^ 2 := by ring
      _ ≤ √p ^ 2 := pow_le_pow_left₀ (by positivity) h6 2
      _ = p := hsp2
  have h7 := moment_le a K (p / D) p hp (by positivity) (fun v hv => split_ge a v hv) h4 h5
  have h8 : p / (p / D) = D := by field_simp
  rw [h8] at h7
  have h9 : 2 * Real.exp 1 * D = 2 * Real.exp 1 * (√p * H) + 4 * Real.exp 1 * (p * K) + ε := by
    rw [hD]; field_simp; ring
  have h10 : √p * H ≤ √p * termJoint a := mul_le_mul_of_nonneg_left hj hsp.le
  have h11 : 0 ≤ √p * termJoint a := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h10 he.le, mul_nonneg he.le h11]

end P2002_01790

theorem OMA.solution : type_of% @OMA.S_arxiv_2002_01790_c2.main := by
  refine ⟨4 * Real.exp 1, fun n a p hp => ?_, fun n a p hp => P2002_01790.two_terms a p hp⟩
  refine (P2002_01790.two_terms a p hp).trans ?_
  have h0 : 0 ≤ OMA.S_arxiv_2002_01790_c2.termMean a := MeasureTheory.integral_nonneg fun z => norm_nonneg _
  have h1 : 0 ≤ OMA.S_arxiv_2002_01790_c2.termFirst a :=
    Real.sSup_nonneg (by rintro r ⟨x, _, rfl⟩; exact MeasureTheory.integral_nonneg fun z => norm_nonneg _)
  have h2 : 0 ≤ OMA.S_arxiv_2002_01790_c2.termSecond a :=
    Real.sSup_nonneg (by rintro r ⟨x, _, rfl⟩; exact MeasureTheory.integral_nonneg fun z => norm_nonneg _)
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h3 : 0 ≤ √p * (OMA.S_arxiv_2002_01790_c2.termFirst a + OMA.S_arxiv_2002_01790_c2.termSecond a) := by
    positivity
  rw [mul_add √p (_ + _)]
  linarith
