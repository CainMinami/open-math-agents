import OMAStatements.S_arxiv_2105_00737_c2
import Mathlib

namespace KentC2105

open OMA.S_arxiv_2105_00737_c2

lemma int_exp (n : ℤ) : ∫ y in (0 : ℝ)..2 * Real.pi, Complex.exp (Complex.I * ((n : ℂ) * y)) =
    if n = 0 then 2 * Real.pi else 0 := by
  split_ifs with h
  · subst h; simp
  · have hc : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (by exact_mod_cast h)
    simp_rw [← mul_assoc]
    rw [integral_exp_mul_complex hc]
    have : Complex.exp (Complex.I * n * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨n, by push_cast; ring⟩
    rw [this]; simp

lemma mode_mul (k l : ℤ × ℤ) (x y : ℝ) : mode k x y * mode l x y = mode (k + l) x y := by
  unfold mode
  rw [← Complex.exp_add]; congr 1; simp; ring

lemma int_mode (k : ℤ × ℤ) : ∫ x in (0 : ℝ)..2 * Real.pi, ∫ y in (0 : ℝ)..2 * Real.pi, mode k x y =
    if k = 0 then ((2 * Real.pi) ^ 2 : ℂ) else 0 := by
  have h : ∀ x y : ℝ, mode k x y = Complex.exp (Complex.I * ((k.1 : ℂ) * x)) *
      Complex.exp (Complex.I * ((k.2 : ℂ) * y)) := by
    intro x y; unfold mode; rw [← Complex.exp_add]; congr 1; ring
  simp_rw [h, intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, int_exp]
  by_cases h1 : k.1 = 0 <;> by_cases h2 : k.2 = 0 <;> simp [h1, h2, Prod.ext_iff, sq]

lemma cont_mode (k : ℤ × ℤ) : Continuous fun p : ℝ × ℝ => mode k p.1 p.2 := by
  unfold mode; fun_prop

lemma coeff_trig (S : Finset (ℤ × ℤ)) (a b : ℤ × ℤ → ℝ) (l : ℤ × ℤ) :
    coeff (trigPoly S a b) l = ∑ k ∈ S, ((if k = l then ((a k : ℂ) - b k * Complex.I) / 2 else 0) +
      if -k = l then ((a k : ℂ) + b k * Complex.I) / 2 else 0) := by
  have h : ∀ x y : ℝ, (trigPoly S a b x y : ℂ) * mode (-l) x y =
      ∑ k ∈ S, (((a k : ℂ) - b k * Complex.I) / 2 * mode (k - l) x y +
        ((a k : ℂ) + b k * Complex.I) / 2 * mode (-k - l) x y) := by
    intro x y
    unfold trigPoly
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [sub_eq_add_neg k, sub_eq_add_neg (-k), ← mode_mul, ← mode_mul, ← mul_assoc, ← mul_assoc, ← add_mul]
    congr 1
    unfold mode
    have e1 : Complex.I * (((-k).1 : ℤ) * (x : ℂ) + ((-k).2 : ℤ) * y) = -(k.1 * x + k.2 * y) * Complex.I := by
      simp; ring
    rw [e1, mul_comm Complex.I, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
    linear_combination ((b k : ℂ) * Complex.sin (k.1 * x + k.2 * y)) * Complex.I_sq
  unfold coeff
  simp_rw [h]
  have hc : ∀ k : ℤ × ℤ, Continuous fun p : ℝ × ℝ => (((a k : ℂ) - b k * Complex.I) / 2 * mode (k - l) p.1 p.2 +
        ((a k : ℂ) + b k * Complex.I) / 2 * mode (-k - l) p.1 p.2) := fun k =>
    (continuous_const.mul (cont_mode _)).add (continuous_const.mul (cont_mode _))
  have hcy : ∀ k x, Continuous fun y : ℝ => mode k x y := fun k x => by unfold mode; fun_prop
  have h1 : ∀ x : ℝ, ∫ y in (0 : ℝ)..2 * Real.pi, ∑ k ∈ S, (((a k : ℂ) - b k * Complex.I) / 2 * mode (k - l) x y +
        ((a k : ℂ) + b k * Complex.I) / 2 * mode (-k - l) x y) = ∑ k ∈ S,
        (((a k : ℂ) - b k * Complex.I) / 2 * (∫ y in (0 : ℝ)..2 * Real.pi, mode (k - l) x y) +
        ((a k : ℂ) + b k * Complex.I) / 2 * ∫ y in (0 : ℝ)..2 * Real.pi, mode (-k - l) x y) := by
    intro x
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      · exact (continuous_const.mul (hcy _ _)).intervalIntegrable _ _
      · exact (continuous_const.mul (hcy _ _)).intervalIntegrable _ _
    · intro k _
      exact ((continuous_const.mul (hcy _ _)).add (continuous_const.mul (hcy _ _))).intervalIntegrable _ _
  have hci : ∀ k, Continuous fun x : ℝ => ∫ y in (0 : ℝ)..2 * Real.pi, mode k x y := fun k =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (cont_mode k) _ _
  simp_rw [h1]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [intervalIntegral.integral_add, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      int_mode, int_mode]
    · have hpi : ((2 * Real.pi) ^ 2 : ℂ) ≠ 0 := by
        have := Real.pi_ne_zero
        exact pow_ne_zero _ (mul_ne_zero two_ne_zero (by exact_mod_cast this))
      simp only [sub_eq_zero]
      rw [mul_ite, mul_ite, mul_zero, mul_zero, add_div, ite_div, ite_div, zero_div,
        mul_div_cancel_right₀ _ hpi, mul_div_cancel_right₀ _ hpi]
    · exact (continuous_const.mul (hci _)).intervalIntegrable _ _
    · exact (continuous_const.mul (hci _)).intervalIntegrable _ _
  · intro k _
    exact ((continuous_const.mul (hci _)).add (continuous_const.mul (hci _))).intervalIntegrable _ _

lemma multiplier_trig (m : ℤ × ℤ → ℝ) (hm : ∀ k, m (-k) = m k) (S : Finset (ℤ × ℤ)) (a b : ℤ × ℤ → ℝ) :
    multiplier m (trigPoly S a b) = trigPoly S (fun k => m k * a k) (fun k => m k * b k) := by
  funext x y
  unfold multiplier
  have h : ∀ l : ℤ × ℤ, (m l : ℂ) * coeff (trigPoly S a b) l * mode l x y =
      ∑ k ∈ S, ((if l = k then (m k : ℂ) * (((a k : ℂ) - b k * Complex.I) / 2) * mode k x y else 0) +
      if l = -k then (m k : ℂ) * (((a k : ℂ) + b k * Complex.I) / 2) * mode (-k) x y else 0) := by
    intro l
    rw [coeff_trig, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_add, add_mul]
    congr 1
    · by_cases h : k = l
      · subst h; simp
      · simp [h, Ne.symm h]
    · by_cases h : -k = l
      · subst h; simp [hm]
      · simp [h, Ne.symm h]
  simp_rw [h]
  rw [Summable.tsum_finsetSum]
  · rw [Complex.re_sum]
    unfold trigPoly
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Summable.tsum_add (hasSum_ite_eq _ _).summable (hasSum_ite_eq _ _).summable, tsum_ite_eq, tsum_ite_eq]
    have e1 : mode k x y = ((Real.cos (k.1 * x + k.2 * y) : ℝ) : ℂ) + ((Real.sin (k.1 * x + k.2 * y) : ℝ) : ℂ) * Complex.I := by
      unfold mode; rw [mul_comm, Complex.exp_mul_I]; push_cast; rfl
    have e2 : mode (-k) x y = ((Real.cos (k.1 * x + k.2 * y) : ℝ) : ℂ) - ((Real.sin (k.1 * x + k.2 * y) : ℝ) : ℂ) * Complex.I := by
      unfold mode
      have : Complex.I * (((-k).1 : ℤ) * (x : ℂ) + ((-k).2 : ℤ) * y) = -(k.1 * x + k.2 * y) * Complex.I := by
        simp; ring
      rw [this, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; push_cast; ring
    have e3 : (m k : ℂ) * (((a k : ℂ) - b k * Complex.I) / 2) * mode k x y +
        (m k : ℂ) * (((a k : ℂ) + b k * Complex.I) / 2) * mode (-k) x y =
        ((m k * a k * Real.cos (k.1 * x + k.2 * y) + m k * b k * Real.sin (k.1 * x + k.2 * y) : ℝ) : ℂ) := by
      rw [e1, e2]; push_cast
      linear_combination (-(m k : ℂ) * b k * Complex.sin (k.1 * x + k.2 * y)) * Complex.I_sq
    rw [e3, Complex.ofReal_re]
  · intro k _
    exact (hasSum_ite_eq _ _).summable.add (hasSum_ite_eq _ _).summable

lemma len_neg (k : ℤ × ℤ) : len (-k) = len k := by simp [len]

lemma deriv_x (S : Finset (ℤ × ℤ)) (a b : ℤ × ℤ → ℝ) (x y : ℝ) :
    deriv (fun x' => trigPoly S a b x' y) x = ∑ k ∈ S, (k.1 : ℝ) *
      (b k * Real.cos (k.1 * x + k.2 * y) - a k * Real.sin (k.1 * x + k.2 * y)) := by
  apply HasDerivAt.deriv
  unfold trigPoly
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h : HasDerivAt (fun x' : ℝ => (k.1 : ℝ) * x' + k.2 * y) (k.1 : ℝ) x := by
    simpa using ((hasDerivAt_id x).const_mul (k.1 : ℝ)).add_const ((k.2 : ℝ) * y)
  exact ((h.cos.const_mul (a k)).add (h.sin.const_mul (b k))).congr_deriv (by ring)

lemma deriv_y (S : Finset (ℤ × ℤ)) (a b : ℤ × ℤ → ℝ) (x y : ℝ) :
    deriv (fun y' => trigPoly S a b x y') y = ∑ k ∈ S, (k.2 : ℝ) *
      (b k * Real.cos (k.1 * x + k.2 * y) - a k * Real.sin (k.1 * x + k.2 * y)) := by
  apply HasDerivAt.deriv
  unfold trigPoly
  refine HasDerivAt.fun_sum fun k _ => ?_
  have h : HasDerivAt (fun y' : ℝ => (k.1 : ℝ) * x + k.2 * y') (k.2 : ℝ) y := by
    simpa using ((hasDerivAt_id y).const_mul (k.2 : ℝ)).const_add ((k.1 : ℝ) * x)
  exact ((h.cos.const_mul (a k)).add (h.sin.const_mul (b k))).congr_deriv (by ring)

lemma advection_zero (S : Finset (ℤ × ℤ)) (a b : ℤ × ℤ → ℝ)
    (hS : ∀ k ∈ S, ∀ l ∈ S, k.1 * l.2 = k.2 * l.1 ∨ k.1 ^ 2 + k.2 ^ 2 = l.1 ^ 2 + l.2 ^ 2) (x y : ℝ) :
    advection (trigPoly S a b) x y = 0 := by
  unfold advection invSqrtLap
  rw [multiplier_trig _ (fun k => by rw [len_neg]), deriv_x, deriv_y, deriv_x, deriv_y]
  set D : ℤ × ℤ → ℝ := fun k => b k * Real.cos (k.1 * x + k.2 * y) - a k * Real.sin (k.1 * x + k.2 * y) with hD
  have e : ∀ (c : ℤ × ℤ → ℝ), ∑ k ∈ S, c k * ((len k)⁻¹ * b k * Real.cos (k.1 * x + k.2 * y) -
      (len k)⁻¹ * a k * Real.sin (k.1 * x + k.2 * y)) = ∑ k ∈ S, c k * (len k)⁻¹ * D k := fun c =>
    Finset.sum_congr rfl fun k _ => by rw [hD]; ring
  rw [e (fun k => (k.2 : ℝ)), e (fun k => (k.1 : ℝ)), Finset.sum_mul_sum, Finset.sum_mul_sum]
  have h1 : ∑ i ∈ S, ∑ j ∈ S, (i.1 : ℝ) * (len i)⁻¹ * D i * ((j.2 : ℝ) * D j) =
      ∑ i ∈ S, ∑ j ∈ S, (i.2 : ℝ) * (len i)⁻¹ * D i * ((j.1 : ℝ) * D j) := by
    have h2 : ∀ i ∈ S, ∀ j ∈ S, (i.1 : ℝ) * (len i)⁻¹ * D i * ((j.2 : ℝ) * D j) -
        (i.2 : ℝ) * (len i)⁻¹ * D i * ((j.1 : ℝ) * D j) =
        (i.1 : ℝ) * (len j)⁻¹ * D i * ((j.2 : ℝ) * D j) - (i.2 : ℝ) * (len j)⁻¹ * D i * ((j.1 : ℝ) * D j) := by
      intro i hi j hj
      rcases hS i hi j hj with h | h
      · have h' : (i.1 : ℝ) * j.2 = i.2 * j.1 := by exact_mod_cast h
        linear_combination ((len i)⁻¹ - (len j)⁻¹) * D i * D j * h'
      · have h' : len i = len j := by
          unfold len; congr 1; exact_mod_cast h
        rw [h']
    have h3 := Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => h2 i hi j hj
    simp only [Finset.sum_sub_distrib] at h3
    have h4 : ∑ i ∈ S, ∑ j ∈ S, (i.1 : ℝ) * (len j)⁻¹ * D i * ((j.2 : ℝ) * D j) =
        ∑ i ∈ S, ∑ j ∈ S, (i.2 : ℝ) * (len i)⁻¹ * D i * ((j.1 : ℝ) * D j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h5 : ∑ i ∈ S, ∑ j ∈ S, (i.2 : ℝ) * (len j)⁻¹ * D i * ((j.1 : ℝ) * D j) =
        ∑ i ∈ S, ∑ j ∈ S, (i.1 : ℝ) * (len i)⁻¹ * D i * ((j.2 : ℝ) * D j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [h4, h5] at h3
    linarith
  rw [h1, sub_self]

end KentC2105

open OMA.S_arxiv_2105_00737_c2 KentC2105 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2105_00737_c2.main := by
  intro κ α _ _ S a b hS
  refine ⟨fun t => trigPoly S (fun k => Real.exp (-κ * len k ^ (2 * α) * t) * a k)
          (fun k => Real.exp (-κ * len k ^ (2 * α) * t) * b k), ⟨?_, ?_, ?_⟩, ?_, fun _ => rfl⟩
  · unfold trigPoly
    fun_prop
  · intro t x y
    unfold trigPoly
    constructor <;> refine Finset.sum_congr rfl fun k _ => ?_
    · have : (k.1 : ℝ) * (x + 2 * Real.pi) + k.2 * y = k.1 * x + k.2 * y + k.1 * (2 * Real.pi) := by ring
      rw [this, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    · have : (k.1 : ℝ) * x + k.2 * (y + 2 * Real.pi) = k.1 * x + k.2 * y + k.2 * (2 * Real.pi) := by ring
      rw [this, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
  · intro t x y _
    dsimp only
    rw [advection_zero _ _ _ hS, fracLap, multiplier_trig _ (fun k => by rw [len_neg])]
    have h : HasDerivAt (fun s => trigPoly S (fun k => Real.exp (-κ * len k ^ (2 * α) * s) * a k)
          (fun k => Real.exp (-κ * len k ^ (2 * α) * s) * b k) x y)
        (∑ k ∈ S, (-κ * len k ^ (2 * α)) * (Real.exp (-κ * len k ^ (2 * α) * t) * a k *
          Real.cos (k.1 * x + k.2 * y) + Real.exp (-κ * len k ^ (2 * α) * t) * b k *
          Real.sin (k.1 * x + k.2 * y))) t := by
      unfold trigPoly
      refine HasDerivAt.fun_sum fun k _ => ?_
      have h1 : HasDerivAt (fun s => Real.exp (-κ * len k ^ (2 * α) * s))
          (Real.exp (-κ * len k ^ (2 * α) * t) * (-κ * len k ^ (2 * α))) t := by
        simpa using ((hasDerivAt_id t).const_mul (-κ * len k ^ (2 * α))).exp
      exact (((h1.mul_const (a k)).mul_const (Real.cos (k.1 * x + k.2 * y))).add
        ((h1.mul_const (b k)).mul_const (Real.sin (k.1 * x + k.2 * y)))).congr_deriv (by ring)
    rw [h.deriv, add_zero]
    unfold trigPoly
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun k _ => ?_
    ring
  · funext x y
    simp [trigPoly]
