import OMAStatements.S_arxiv_2209_06757_c2

/-!
# Proof of `arxiv-2209.06757-c2`

Self-contained proof of Proposition 2(1), eq. `integral-p-exp`,
Theorem `thm:max-mult` (with exact `(n + m)`-th derivative formula),
eq. `Delta-F` Kummer-type factorization, eq. `proof-Hille` identity,
Proposition `m3` (delayed-PD pendulum triple root, frequency bound, strict
intermediate MID dominance), and the GMID quadruple root.
Credit: @yhay81
-/

open MeasureTheory Polynomial Set Filter
open scoped Matrix Matrix.Norms.L2Operator ContDiff

namespace OMA.P_arxiv_2209_06757_c2

open OMA.S_arxiv_2209_06757_c2

-- (1) Parent lemma: Proposition 2(1), eq. (5)
private lemma parent_prop :
    ∀ {n : ℕ} (A₀ Aτ : Matrix (Fin n) (Fin n) ℝ)
      (τ : ℝ) (_hτ : 0 < τ) (root : ℂ)
      (_hroot : ∃ v : Fin n → ℂ,
        v ≠ 0 ∧ characteristicMatrix A₀ Aτ τ root *ᵥ v = root • v),
      ‖root‖ ≤ ‖characteristicMatrix A₀ Aτ τ root‖ := by
  intro n A₀ Aτ τ _ root ⟨v, hv, heig⟩
  let M := characteristicMatrix A₀ Aτ τ root
  let u : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 v
  have hu_ne : u ≠ 0 := by
    intro h0; apply hv; ext i; exact congrArg (fun w => w.ofLp i) h0
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  have h1 : ‖WithLp.toLp 2 (M *ᵥ v)‖ ≤ ‖M‖ * ‖u‖ :=
    Matrix.l2_opNorm_mulVec M u
  have h2 : WithLp.toLp 2 (M *ᵥ v) = root • u := by
    ext i; exact congrFun heig i
  rw [h2, norm_smul] at h1
  exact le_of_mul_le_mul_right h1 hu_pos

-- Polynomial helpers
private lemma evalC_add (p q : Polynomial ℝ) (z : ℂ) :
    evalC (p + q) z = evalC p z + evalC q z := by
  simp [evalC]

private lemma evalC_sub (p q : Polynomial ℝ) (z : ℂ) :
    evalC (p - q) z = evalC p z - evalC q z := by
  simp [evalC]

private lemma evalC_mul (p q : Polynomial ℝ) (z : ℂ) :
    evalC (p * q) z = evalC p z * evalC q z := by
  simp [evalC]

private lemma evalC_smul (c : ℝ) (p : Polynomial ℝ) (z : ℂ) :
    evalC (C c * p) z = (c : ℂ) * evalC p z := by
  simp [evalC]

private lemma evalC_X (z : ℂ) : evalC X z = z := by
  simp [evalC]

private lemma evalC_C (c : ℝ) (z : ℂ) : evalC (C c) z = (c : ℂ) := by
  simp [evalC]

private lemma evalC_zero (z : ℂ) : evalC 0 z = 0 := by
  simp [evalC]

private lemma evalC_pow (p : Polynomial ℝ) (k : ℕ) (z : ℂ) :
    evalC (p ^ k) z = (evalC p z) ^ k := by
  simp [evalC, Polynomial.eval₂_pow]

private lemma evalC_ofReal (p : Polynomial ℝ) (t : ℝ) :
    evalC p (t : ℂ) = ((p.eval t : ℝ) : ℂ) := by
  simp [evalC, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range]

private lemma hasDerivAt_evalC (p : Polynomial ℝ) (z : ℂ) :
    HasDerivAt (evalC p) (evalC (derivative p) z) z := by
  unfold evalC
  have h := (p.map Complex.ofRealHom).hasDerivAt z
  rw [Polynomial.derivative_map] at h
  simpa only [Polynomial.eval_map] using h

private lemma hasDerivAt_evalC_real (p : Polynomial ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ => evalC p (s : ℂ)) (evalC (derivative p) (t : ℂ)) t := by
  have hfun : (fun s : ℝ => evalC p (s : ℂ)) = fun s => Complex.ofRealCLM (p.eval s) := by
    ext s; exact evalC_ofReal p s
  rw [hfun, evalC_ofReal]
  exact Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (p.hasDerivAt t)

private lemma contDiff_evalC (p : Polynomial ℝ) : ContDiff ℂ ∞ (evalC p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have : evalC (p + q) = fun z => evalC p z + evalC q z := by ext z; exact evalC_add p q z
    rw [this]; exact hp.add hq
  | monomial n a =>
    have : evalC (monomial n a) = fun z => (a : ℂ) * z ^ n := by
      ext z; simp [evalC, Polynomial.eval₂_monomial]
    rw [this]; exact contDiff_const.mul (contDiff_id.pow n)

private lemma iteratedDeriv_evalC (k : ℕ) (p : Polynomial ℝ) (z : ℂ) :
    iteratedDeriv k (evalC p) z = evalC (derivative^[k] p) z := by
  induction k generalizing p z with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply]
    have hd : deriv (evalC p) = evalC (derivative p) := by
      ext w; exact (hasDerivAt_evalC p w).deriv
    rw [hd, ih]

private lemma iteratedDeriv_iteratedDeriv (k m : ℕ) (f : ℂ → ℂ) (x : ℂ) :
    iteratedDeriv k (iteratedDeriv m f) x = iteratedDeriv (k + m) f x := by
  rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
    Function.iterate_add_apply]

private lemma iteratedDeriv_comp_add_const' (k : ℕ) (f : ℂ → ℂ) (c x : ℂ) :
    iteratedDeriv k (fun w => f (w + c)) x = iteratedDeriv k f (x + c) := by
  induction k generalizing f x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    have hd : deriv (fun w => f (w + c)) = fun w => deriv f (w + c) := by
      ext w; exact deriv_comp_add_const f c w
    rw [hd, ih]

private lemma iterate_deriv_zero (k : ℕ) : derivative^[k] (0 : Polynomial ℝ) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, Polynomial.derivative_zero, ih]

private lemma eval_iterated_deriv_zero_eq_coeff (k : ℕ) (p : Polynomial ℝ) :
    (derivative^[k] p).eval 0 = (k.factorial : ℝ) * p.coeff k := by
  induction k generalizing p with
  | zero => simp [Polynomial.coeff_zero_eq_eval_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, Polynomial.coeff_derivative, Nat.factorial_succ]
    push_cast; ring

private lemma iterate_deriv_eq_zero_of_natDegree_lt {k : ℕ} {p : Polynomial ℝ}
    (h : p.natDegree < k) : derivative^[k] p = 0 := by
  induction k generalizing p with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    by_cases hp : p.natDegree = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero hp, Polynomial.derivative_C]
      exact iterate_deriv_zero k
    · exact ih (by have := Polynomial.natDegree_derivative_le p; omega)

private lemma iterate_deriv_eq_zero_of_coeff_zero {m : ℕ} {p : Polynomial ℝ}
    (h : ∀ k, m ≤ k → p.coeff k = 0) : derivative^[m] p = 0 := by
  by_cases hp : p = 0
  · subst hp; exact iterate_deriv_zero m
  · have hlt : p.natDegree < m := by
      by_contra hge; push Not at hge
      exact Polynomial.leadingCoeff_ne_zero.mpr hp (h _ hge)
    exact iterate_deriv_eq_zero_of_natDegree_lt hlt

-- (2) Inductive integration-by-parts identity
private lemma integral_poly_exp :
    ∀ (p : Polynomial ℝ) (z : ℂ), z ≠ 0 →
      ∫ t in (0 : ℝ)..1, evalC p (t : ℂ) * Complex.exp (-z * (t : ℂ)) =
        ∑ k ∈ Finset.range (p.natDegree + 1),
          (evalC (derivative^[k] p) 0 -
            evalC (derivative^[k] p) 1 * Complex.exp (-z)) / z ^ (k + 1) := by
  suffices h : ∀ d : ℕ, ∀ (p : Polynomial ℝ), p.natDegree ≤ d → ∀ z : ℂ, z ≠ 0 →
      ∫ t in (0 : ℝ)..1, evalC p (t : ℂ) * Complex.exp (-z * (t : ℂ)) =
        ∑ k ∈ Finset.range (d + 1),
          (evalC (derivative^[k] p) 0 -
            evalC (derivative^[k] p) 1 * Complex.exp (-z)) / z ^ (k + 1) by
    intro p z hz; exact h p.natDegree p le_rfl z hz
  intro d
  induction d with
  | zero =>
    intro p hp z hz
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hp)]
    set c := p.coeff 0
    have hderiv : ∀ t : ℝ,
        HasDerivAt (fun s : ℝ => -(evalC (C c) (s : ℂ)) * Complex.exp (-z * (s : ℂ)) / z)
          (evalC (C c) (t : ℂ) * Complex.exp (-z * (t : ℂ))) t := by
      intro t
      have he : HasDerivAt (fun s : ℝ => Complex.exp (-z * (s : ℂ)))
          (-z * Complex.exp (-z * (t : ℂ))) t := by
        have h1 : HasDerivAt (fun s : ℝ => -z * (s : ℂ)) (-z) t := by
          simpa using Complex.ofRealCLM.hasDerivAt.const_mul (-z)
        simpa [mul_comm] using h1.cexp
      have h2 := ((he.const_mul (-(c : ℂ))).div_const z)
      refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => by simp [evalC_C])
      rw [evalC_C]; field_simp [hz]
    have hcont : Continuous (fun t : ℝ => evalC (C c) (t : ℂ) * Complex.exp (-z * (t : ℂ))) := by
      simp only [evalC_C]; fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
      (hcont.intervalIntegrable (μ := volume) 0 1)]
    simp [evalC]; ring
  | succ d ih =>
    intro p hp z hz
    have hstep : ∫ t in (0 : ℝ)..1, evalC p (t : ℂ) * Complex.exp (-z * (t : ℂ)) =
        (evalC p 0 - evalC p 1 * Complex.exp (-z)) / z +
        (1 / z) * ∫ t in (0 : ℝ)..1, evalC (derivative p) (t : ℂ) * Complex.exp (-z * (t : ℂ)) := by
      let F : ℝ → ℂ := fun s => -(evalC p (s : ℂ)) * Complex.exp (-z * (s : ℂ)) / z
      let f1 : ℝ → ℂ := fun t => evalC p (t : ℂ) * Complex.exp (-z * (t : ℂ))
      let f2 : ℝ → ℂ := fun t => -(evalC (derivative p) (t : ℂ) * Complex.exp (-z * (t : ℂ)) / z)
      have hderiv : ∀ t : ℝ, HasDerivAt F (f1 t + f2 t) t := by
        intro t
        have hp_d := hasDerivAt_evalC_real p t
        have he_d : HasDerivAt (fun s : ℝ => Complex.exp (-z * (s : ℂ)))
            (-z * Complex.exp (-z * (t : ℂ))) t := by
          have h1 : HasDerivAt (fun s : ℝ => -z * (s : ℂ)) (-z) t := by
            simpa using Complex.ofRealCLM.hasDerivAt.const_mul (-z)
          simpa [mul_comm] using h1.cexp
        have hm := (hp_d.neg.mul he_d).div_const z
        refine hm.congr_deriv ?_
        simp only [Pi.neg_apply]; dsimp only [f1, f2]; field_simp [hz]; ring
      have hc1 : Continuous f1 :=
        ((contDiff_evalC p).continuous.comp Complex.continuous_ofReal).mul (by fun_prop)
      have hc2 : Continuous f2 :=
        (((contDiff_evalC (derivative p)).continuous.comp Complex.continuous_ofReal).mul
          (by fun_prop)).div_const z |>.neg
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
        ((hc1.add hc2).intervalIntegrable (μ := volume) 0 1)
      rw [intervalIntegral.integral_add (hc1.intervalIntegrable (μ := volume) 0 1)
        (hc2.intervalIntegrable (μ := volume) 0 1)] at hftc
      have hf2_eq : ∫ t in (0 : ℝ)..1, f2 t =
          -(1 / z) * ∫ t in (0 : ℝ)..1, evalC (derivative p) (t : ℂ) * Complex.exp (-z * (t : ℂ)) := by
        dsimp only [f2]
        rw [intervalIntegral.integral_neg, intervalIntegral.integral_div]
        ring
      have hFsub : F 1 - F 0 = (evalC p 0 - evalC p 1 * Complex.exp (-z)) / z := by
        dsimp only [F]; simp; ring
      rw [hf2_eq, hFsub] at hftc
      exact eq_of_sub_eq_zero (by linear_combination hftc)
    have hdeg_d : (derivative p).natDegree ≤ d := by
      have := Polynomial.natDegree_derivative_le p; omega
    rw [hstep, ih (derivative p) hdeg_d z hz, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Function.iterate_zero, id_eq, zero_add, pow_one,
      Function.iterate_succ_apply]
    have hsum : ∑ k ∈ Finset.range (d + 1),
        (1 / z) * ((evalC (derivative^[k] (derivative p)) 0 -
          evalC (derivative^[k] (derivative p)) 1 * Complex.exp (-z)) / z ^ (k + 1)) =
        ∑ k ∈ Finset.range (d + 1),
          (evalC (derivative^[k] (derivative p)) 0 -
            evalC (derivative^[k] (derivative p)) 1 * Complex.exp (-z)) / z ^ (k + 1 + 1) := by
      apply Finset.sum_congr rfl; intro k _
      field_simp [hz]; ring
    rw [hsum]; ring

-- Beta integral by induction
private lemma beta_int (p q : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ p * (1 - t) ^ q =
      (p.factorial * q.factorial : ℝ) / ((p + q + 1).factorial : ℝ) := by
  induction p generalizing q with
  | zero =>
    let F : ℝ → ℝ := fun t => -((1 - t) ^ (q + 1)) / (q + 1 : ℝ)
    have hd : ∀ t : ℝ, HasDerivAt F (t ^ 0 * (1 - t) ^ q) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      refine (((h1.pow (q + 1)).neg).div_const (q + 1 : ℝ)).congr_deriv ?_
      have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hq1]; push_cast; simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((by fun_prop : Continuous fun t : ℝ => t ^ 0 * (1 - t) ^ q).intervalIntegrable (μ := volume) 0 1)]
    simp only [F, sub_self, zero_pow (Nat.succ_ne_zero q), neg_zero, zero_div, sub_zero,
      one_pow, zero_add, Nat.factorial_zero, Nat.cast_one, one_mul]
    rw [Nat.factorial_succ]; push_cast
    have hq : (q.factorial : ℝ) ≠ 0 := by positivity
    have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hq, hq1]; ring
  | succ p ih =>
    let F : ℝ → ℝ := fun t => -(t ^ (p + 1) * (1 - t) ^ (q + 1)) / (q + 1 : ℝ)
    let f1 : ℝ → ℝ := fun t => t ^ (p + 1) * (1 - t) ^ q
    let f2 : ℝ → ℝ := fun t => -((p + 1 : ℝ) / (q + 1 : ℝ) * (t ^ p * (1 - t) ^ (q + 1)))
    have hd : ∀ t : ℝ, HasDerivAt F (f1 t + f2 t) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => s ^ (p + 1)) ((p + 1 : ℝ) * t ^ p) t := by
        simpa using (hasDerivAt_pow (p + 1) t)
      have h2 : HasDerivAt (fun s : ℝ => (1 - s) ^ (q + 1)) (-(q + 1 : ℝ) * (1 - t) ^ q) t := by
        have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
          simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
        exact (hsub.pow (q + 1)).congr_deriv (by push_cast; simp; ring)
      refine (((h1.mul h2).neg).div_const (q + 1 : ℝ)).congr_deriv ?_
      dsimp only [f1, f2]
      have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hq1]; ring
    have hc1 : Continuous f1 := by fun_prop
    have hc2 : Continuous f2 := by fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((hc1.add hc2).intervalIntegrable (μ := volume) 0 1)
    rw [intervalIntegral.integral_add (hc1.intervalIntegrable (μ := volume) 0 1)
      (hc2.intervalIntegrable (μ := volume) 0 1)] at hftc
    have hF0 : F 1 - F 0 = 0 := by simp [F]
    rw [hF0] at hftc
    have hf2 : ∫ t in (0 : ℝ)..1, f2 t =
        -((p + 1 : ℝ) / (q + 1 : ℝ)) * ∫ t in (0 : ℝ)..1, t ^ p * (1 - t) ^ (q + 1) := by
      dsimp only [f2]
      rw [intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]; ring
    rw [hf2, ih (q + 1)] at hftc
    have heq : ∫ t in (0 : ℝ)..1, f1 t =
        ((p + 1 : ℝ) / (q + 1 : ℝ)) *
          ((p.factorial * (q + 1).factorial : ℝ) / ((p + (q + 1) + 1).factorial : ℝ)) := by
      linarith
    rw [heq]
    have hidx : p + 1 + q + 1 = p + (q + 1) + 1 := by omega
    rw [hidx, Nat.factorial_succ p, Nat.factorial_succ q]
    push_cast
    have hq1 : (q : ℝ) + 1 ≠ 0 := by positivity
    have hden : ((p + (q + 1) + 1).factorial : ℝ) ≠ 0 := by positivity
    field_simp [hq1, hden]

-- Derivative of w ↦ ∫₀¹ q(t) exp(c t w) dt
private lemma hasDerivAt_integral_exp (q : ℝ → ℝ) (hq : ContinuousOn q (Icc 0 1))
    (c : ℂ) (lam : ℂ) :
    HasDerivAt (fun w : ℂ => ∫ t in (0 : ℝ)..1, (q t : ℂ) * Complex.exp (c * (t : ℂ) * w))
      (∫ t in (0 : ℝ)..1, ((q t * t : ℝ) : ℂ) * c * Complex.exp (c * (t : ℂ) * lam)) lam := by
  obtain ⟨tmax, _, htmax⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hq.norm
  let M : ℝ := ‖q tmax‖
  let F : ℂ → ℂ := fun w => ∫ t in (0 : ℝ)..1, (q t : ℂ) * Complex.exp (c * (t : ℂ) * w)
  let dF : ℂ := ∫ t in (0 : ℝ)..1, ((q t * t : ℝ) : ℂ) * c * Complex.exp (c * (t : ℂ) * lam)
  rw [hasDerivAt_iff_tendsto_slope_zero]
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  let B : ℝ := (1 + M) * (1 + ‖c‖) * (1 + ‖c‖) * Real.exp (‖c‖ * (‖lam‖ + 1))
  have hB_pos : 0 < B := by positivity
  refine ⟨min 1 (ε / B), lt_min one_pos (div_pos hε hB_pos), fun h hh_ne hh_lt => ?_⟩
  have hh1 : ‖h‖ ≤ 1 := (lt_of_lt_of_le (by simpa using hh_lt) (min_le_left _ _)).le
  have hhB : ‖h‖ * B < ε := by
    have hlt : ‖h‖ < ε / B := lt_of_lt_of_le (by simpa using hh_lt) (min_le_right _ _)
    exact (lt_div_iff₀ hB_pos).mp hlt
  have hcont_w : ∀ w : ℂ, ContinuousOn (fun t : ℝ => (q t : ℂ) * Complex.exp (c * (t : ℂ) * w)) (Icc 0 1) :=
    fun w => (Complex.continuous_ofReal.comp_continuousOn hq).mul (by fun_prop)
  have hcont_d : ContinuousOn (fun t : ℝ => ((q t * t : ℝ) : ℂ) * c * Complex.exp (c * (t : ℂ) * lam)) (Icc 0 1) :=
    ((Complex.continuous_ofReal.comp_continuousOn (hq.mul continuousOn_id)).mul continuousOn_const).mul
      (by fun_prop)
  have hrew : h⁻¹ • (F (lam + h) - F lam) - dF =
      ∫ t in (0 : ℝ)..1, (q t : ℂ) * Complex.exp (c * (t : ℂ) * lam) *
        ((Complex.exp (c * (t : ℂ) * h) - 1 - c * (t : ℂ) * h) / h) := by
    dsimp only [F, dF, smul_eq_mul]
    rw [← intervalIntegral.integral_sub
      ((hcont_w (lam + h)).intervalIntegrable_of_Icc (μ := volume) (by norm_num))
      ((hcont_w lam).intervalIntegrable_of_Icc (μ := volume) (by norm_num))]
    rw [← intervalIntegral.integral_const_mul]
    rw [← intervalIntegral.integral_sub
      (show IntervalIntegrable (fun t : ℝ => h⁻¹ * ((q t : ℂ) * Complex.exp (c * (t : ℂ) * (lam + h)) -
        (q t : ℂ) * Complex.exp (c * (t : ℂ) * lam))) volume 0 1 from
        (((hcont_w (lam + h)).sub (hcont_w lam)).const_mul h⁻¹).intervalIntegrable_of_Icc (by norm_num))
      (hcont_d.intervalIntegrable_of_Icc (μ := volume) (by norm_num))]
    congr 1; ext t
    have hh0 : h ≠ 0 := hh_ne
    rw [mul_add, Complex.exp_add]
    push_cast; field_simp [hh0]
  rw [dist_eq_norm, hrew]
  -- Bound |exp u - 1 - u| ≤ |u|^2 * exp |u|
  have hexp_rem : ∀ u : ℂ, ‖Complex.exp u - 1 - u‖ ≤ ‖u‖ ^ 2 * Real.exp ‖u‖ := by
    intro u
    have hsum : HasSum (fun k : ℕ => u ^ k / (k.factorial : ℂ)) (Complex.exp u) := by
      simpa only [← Complex.exp_eq_exp_ℂ] using NormedSpace.expSeries_div_hasSum_exp u
    have hshift : HasSum (fun k : ℕ => u ^ (k + 2) / ((k + 2).factorial : ℂ))
        (Complex.exp u - 1 - u) := by
      have h1 := (hasSum_nat_add_iff' 2).mpr hsum
      simpa [Finset.sum_range_succ, pow_zero, pow_one, Nat.factorial, sub_sub] using h1
    have hbd : ∀ k : ℕ, ‖u ^ (k + 2) / ((k + 2).factorial : ℂ)‖ ≤
        ‖u‖ ^ 2 * (‖u‖ ^ k / (k.factorial : ℝ)) := by
      intro k
      rw [norm_div, norm_pow, Complex.norm_natCast, pow_add]
      have hfac : (k.factorial : ℝ) ≤ ((k + 2).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (by omega)
      calc ‖u‖ ^ k * ‖u‖ ^ 2 / ((k + 2).factorial : ℝ)
          ≤ ‖u‖ ^ k * ‖u‖ ^ 2 / (k.factorial : ℝ) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hfac
        _ = ‖u‖ ^ 2 * (‖u‖ ^ k / (k.factorial : ℝ)) := by ring
    have hsum_maj := (Real.summable_pow_div_factorial ‖u‖).mul_left (‖u‖ ^ 2)
    have hnorm := norm_tsum_le_tsum_norm (hshift.summable.norm)
    rw [hshift.tsum_eq] at hnorm
    calc ‖Complex.exp u - 1 - u‖
        ≤ ∑' k : ℕ, ‖u ^ (k + 2) / ((k + 2).factorial : ℂ)‖ := hnorm
      _ ≤ ∑' k : ℕ, ‖u‖ ^ 2 * (‖u‖ ^ k / (k.factorial : ℝ)) :=
          Summable.tsum_le_tsum hbd hshift.summable.norm hsum_maj
      _ = ‖u‖ ^ 2 * ∑' k : ℕ, ‖u‖ ^ k / (k.factorial : ℝ) := tsum_mul_left
      _ = ‖u‖ ^ 2 * Real.exp ‖u‖ := by
          have hr : HasSum (fun k : ℕ => ‖u‖ ^ k / (k.factorial : ℝ)) (Real.exp ‖u‖) := by
            simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp ‖u‖
          rw [hr.tsum_eq]
  have hle := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0 : ℝ) ≤ 1)
    (f := fun t => (q t : ℂ) * Complex.exp (c * (t : ℂ) * lam) *
      ((Complex.exp (c * (t : ℂ) * h) - 1 - c * (t : ℂ) * h) / h))
    (g := fun _ => ‖h‖ * B)
    (by
      filter_upwards with t ht
      rw [norm_mul, norm_mul, Complex.norm_real, norm_div]
      have hu_norm : ‖c * (t : ℂ) * h‖ ≤ ‖c‖ * ‖h‖ := by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le,
          show ‖c‖ * t * ‖h‖ = (‖c‖ * ‖h‖) * t by ring]
        exact mul_le_of_le_one_right (by positivity) ht.2
      have hu_le : ‖c * (t : ℂ) * h‖ ≤ ‖c‖ :=
        calc ‖c * (t : ℂ) * h‖ ≤ ‖c‖ * ‖h‖ := hu_norm
          _ ≤ ‖c‖ * 1 := mul_le_mul_of_nonneg_left hh1 (norm_nonneg c)
          _ = ‖c‖ := mul_one _
      have hr : ‖Complex.exp (c * (t : ℂ) * h) - 1 - c * (t : ℂ) * h‖ / ‖h‖ ≤
          ‖h‖ * (‖c‖ ^ 2 * Real.exp ‖c‖) := by
        rw [div_le_iff₀ (norm_pos_iff.mpr hh_ne)]
        calc ‖Complex.exp (c * (t : ℂ) * h) - 1 - c * (t : ℂ) * h‖
            ≤ ‖c * (t : ℂ) * h‖ ^ 2 * Real.exp ‖c * (t : ℂ) * h‖ := hexp_rem _
          _ ≤ (‖c‖ * ‖h‖) ^ 2 * Real.exp ‖c‖ :=
              mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hu_norm 2)
                (Real.exp_le_exp.mpr hu_le) (Real.exp_pos _).le (by positivity)
          _ = ‖h‖ * (‖c‖ ^ 2 * Real.exp ‖c‖) * ‖h‖ := by ring
      have he_lam : ‖Complex.exp (c * (t : ℂ) * lam)‖ ≤ Real.exp (‖c‖ * ‖lam‖) := by
        rw [Complex.norm_exp]
        apply Real.exp_le_exp.mpr
        calc (c * (t : ℂ) * lam).re ≤ ‖c * (t : ℂ) * lam‖ := Complex.re_le_norm _
          _ = (‖c‖ * ‖lam‖) * t := by
              rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]; ring
          _ ≤ ‖c‖ * ‖lam‖ := mul_le_of_le_one_right (by positivity) ht.2
      have hqt : ‖q t‖ ≤ M := htmax ⟨ht.1.le, ht.2⟩
      calc ‖q t‖ * ‖Complex.exp (c * (t : ℂ) * lam)‖ *
            (‖Complex.exp (c * (t : ℂ) * h) - 1 - c * (t : ℂ) * h‖ / ‖h‖)
          ≤ M * Real.exp (‖c‖ * ‖lam‖) * (‖h‖ * (‖c‖ ^ 2 * Real.exp ‖c‖)) := by
            apply mul_le_mul (mul_le_mul hqt he_lam (norm_nonneg _) (norm_nonneg _))
              hr (by positivity) (by positivity)
        _ = ‖h‖ * (M * ‖c‖ ^ 2 * Real.exp (‖c‖ * (‖lam‖ + 1))) := by
            rw [mul_add, mul_one, Real.exp_add]; ring
        _ ≤ ‖h‖ * B := by
            apply mul_le_mul_of_nonneg_left _ (norm_nonneg h)
            dsimp only [B]
            have h1 : M ≤ 1 + M := by linarith
            have h2 : ‖c‖ ^ 2 ≤ (1 + ‖c‖) * (1 + ‖c‖) := by nlinarith [norm_nonneg c]
            have h12 : M * ‖c‖ ^ 2 ≤ (1 + M) * ((1 + ‖c‖) * (1 + ‖c‖)) :=
              mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
            rw [show (1 + M) * (1 + ‖c‖) * (1 + ‖c‖) = (1 + M) * ((1 + ‖c‖) * (1 + ‖c‖)) by ring]
            exact mul_le_mul_of_nonneg_right h12 (Real.exp_pos _).le)
    (intervalIntegrable_const (μ := volume))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hle
  linarith

private lemma iteratedDeriv_integral_exp (k : ℕ) (q : ℝ → ℝ) (hq : ContinuousOn q (Icc 0 1))
    (c lam : ℂ) :
    iteratedDeriv k (fun w : ℂ => ∫ t in (0 : ℝ)..1, (q t : ℂ) * Complex.exp (c * (t : ℂ) * w)) lam =
      c ^ k * ∫ t in (0 : ℝ)..1, ((q t * t ^ k : ℝ) : ℂ) * Complex.exp (c * (t : ℂ) * lam) := by
  induction k generalizing q lam with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hd : deriv (fun w : ℂ => ∫ t in (0 : ℝ)..1, (q t : ℂ) * Complex.exp (c * (t : ℂ) * w)) =
        fun w : ℂ => c * ∫ t in (0 : ℝ)..1, ((q t * t : ℝ) : ℂ) * Complex.exp (c * (t : ℂ) * w) := by
      ext w
      rw [(hasDerivAt_integral_exp q hq c w).deriv, ← intervalIntegral.integral_const_mul]
      congr 1; ext t; ring
    rw [hd, iteratedDeriv_const_mul_field]
    rw [ih (fun t => q t * t) (hq.mul continuousOn_id) lam, ← mul_assoc, ← pow_succ']
    congr 2; ext t; push_cast; ring

private lemma contDiff_integral_exp (q : ℝ → ℝ) (hq : ContinuousOn q (Icc 0 1)) (c : ℂ) :
    ContDiff ℂ ∞ (fun w : ℂ => ∫ t in (0 : ℝ)..1, (q t : ℂ) * Complex.exp (c * (t : ℂ) * w)) := by
  rw [contDiff_infty]
  intro k
  induction k generalizing q with
  | zero =>
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun w =>
      (hasDerivAt_integral_exp q hq c w).continuousAt
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 by push_cast; rfl,
      contDiff_succ_iff_deriv]
    refine ⟨fun w => (hasDerivAt_integral_exp q hq c w).differentiableAt, ?_, ?_⟩
    · simp
    · have hd : deriv (fun w : ℂ => ∫ t in (0 : ℝ)..1, (q t : ℂ) * Complex.exp (c * (t : ℂ) * w)) =
          fun w : ℂ => c * ∫ t in (0 : ℝ)..1, ((q t * t : ℝ) : ℂ) * Complex.exp (c * (t : ℂ) * w) := by
        ext w
        rw [(hasDerivAt_integral_exp q hq c w).deriv, ← intervalIntegral.integral_const_mul]
        congr 1; ext t; ring
      rw [hd]
      exact contDiff_const.mul (ih (fun t => q t * t) (hq.mul continuousOn_id))

private lemma nat_le_infty (k : ℕ) : (k : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.mpr le_top

private lemma nat_add_one_le_infty (k : ℕ) : (k : WithTop ℕ∞) + 1 ≤ ∞ := by
  rw [show (k : WithTop ℕ∞) + 1 = ((k + 1 : ℕ) : WithTop ℕ∞) by push_cast; rfl]
  exact nat_le_infty (k + 1)

-- Iterated derivative of (lam - lam0)^N * G(lam) at lam0
private lemma iteratedDeriv_pow_mul_lt {N k : ℕ} {G : ℂ → ℂ} {lam0 : ℂ}
    (hk : k < N) (hG : ContDiff ℂ ∞ G) :
    iteratedDeriv k (fun lam => (lam - lam0) ^ N * G lam) lam0 = 0 := by
  have hp : ContDiff ℂ ∞ (fun lam : ℂ => (lam - lam0) ^ N) := (contDiff_id.sub contDiff_const).pow N
  rw [iteratedDeriv_fun_mul (hp.contDiffAt.of_le (nat_le_infty k)) (hG.contDiffAt.of_le (nat_le_infty k))]
  apply Finset.sum_eq_zero; intro i hi
  have hi_le : i ≤ k := Finset.mem_range_succ_iff.mp hi
  have hpi : iteratedDeriv i (fun lam : ℂ => (lam - lam0) ^ N) lam0 = 0 := by
    have hshift : (fun lam : ℂ => (lam - lam0) ^ N) = fun lam => (fun w => w ^ N) (lam + (-lam0)) := by
      ext lam; simp [sub_eq_add_neg]
    rw [hshift, iteratedDeriv_comp_add_const' i (fun w => w ^ N) (-lam0) lam0,
      add_neg_cancel, iteratedDeriv_pow]
    simp [zero_pow (by omega : N - i ≠ 0)]
  rw [hpi]; simp

private lemma iteratedDeriv_pow_mul_eq {N : ℕ} {G : ℂ → ℂ} {lam0 : ℂ}
    (hG : ContDiff ℂ ∞ G) :
    iteratedDeriv N (fun lam => (lam - lam0) ^ N * G lam) lam0 = (N.factorial : ℂ) * G lam0 := by
  have hp : ContDiff ℂ ∞ (fun lam : ℂ => (lam - lam0) ^ N) := (contDiff_id.sub contDiff_const).pow N
  rw [iteratedDeriv_fun_mul (hp.contDiffAt.of_le (nat_le_infty N)) (hG.contDiffAt.of_le (nat_le_infty N))]
  rw [Finset.sum_eq_single N]
  · simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, iteratedDeriv_zero]
    have hshift : (fun lam : ℂ => (lam - lam0) ^ N) = fun lam => (fun w => w ^ N) (lam + (-lam0)) := by
      ext lam; simp [sub_eq_add_neg]
    rw [hshift, iteratedDeriv_comp_add_const' N (fun w => w ^ N) (-lam0) lam0,
      add_neg_cancel, iteratedDeriv_pow]
    simp [Nat.descFactorial_self]
  · intro i hi hne
    have hi_lt : i < N := lt_of_le_of_ne (Finset.mem_range_succ_iff.mp hi) hne
    have hshift : (fun lam : ℂ => (lam - lam0) ^ N) = fun lam => (fun w => w ^ N) (lam + (-lam0)) := by
      ext lam; simp [sub_eq_add_neg]
    rw [hshift, iteratedDeriv_comp_add_const' i (fun w => w ^ N) (-lam0) lam0,
      add_neg_cancel, iteratedDeriv_pow]
    simp [zero_pow (by omega : N - i ≠ 0)]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self N)) h

private lemma iteratedDeriv_pow_mul_succ {N : ℕ} {G : ℂ → ℂ} {lam0 : ℂ}
    (hG : ContDiff ℂ ∞ G) :
    iteratedDeriv (N + 1) (fun lam => (lam - lam0) ^ N * G lam) lam0 =
      ((N + 1).factorial : ℂ) * deriv G lam0 := by
  have hp : ContDiff ℂ ∞ (fun lam : ℂ => (lam - lam0) ^ N) := (contDiff_id.sub contDiff_const).pow N
  rw [iteratedDeriv_fun_mul (hp.contDiffAt.of_le (nat_add_one_le_infty N)) (hG.contDiffAt.of_le (nat_add_one_le_infty N))]
  rw [Finset.sum_eq_single N]
  · have hshift : (fun lam : ℂ => (lam - lam0) ^ N) = fun lam => (fun w => w ^ N) (lam + (-lam0)) := by
      ext lam; simp [sub_eq_add_neg]
    rw [hshift, iteratedDeriv_comp_add_const' N (fun w => w ^ N) (-lam0) lam0,
      add_neg_cancel, iteratedDeriv_pow]
    simp only [Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self,
      Nat.add_sub_cancel_left, iteratedDeriv_one, Nat.choose_succ_self_right, Nat.factorial_succ]
    push_cast; ring
  · intro i hi hne
    have hi_le : i ≤ N + 1 := Finset.mem_range_succ_iff.mp hi
    have hshift : (fun lam : ℂ => (lam - lam0) ^ N) = fun lam => (fun w => w ^ N) (lam + (-lam0)) := by
      ext lam; simp [sub_eq_add_neg]
    rw [hshift, iteratedDeriv_comp_add_const' i (fun w => w ^ N) (-lam0) lam0,
      add_neg_cancel, iteratedDeriv_pow]
    by_cases hlt : i < N
    · simp [zero_pow (by omega : N - i ≠ 0)]
    · have : i = N + 1 := by omega
      subst this
      have : N.descFactorial (N + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_succ_self N)
      simp
  · intro h
    exact absurd (Finset.mem_range.mpr (by change N < N + 2; omega)) (by simpa only [Nat.succ_eq_add_one] using h)

-- Uniqueness of retarded quasipolynomial with vanishing derivatives of order < n + m
private lemma quasipoly_unique {n m : ℕ} {τ : ℝ} (hτ : 0 < τ)
    {Q0 Qtau : Polynomial ℝ}
    (hQ0 : ∀ k, n ≤ k → Q0.coeff k = 0)
    (hQtau : ∀ k, m ≤ k → Qtau.coeff k = 0)
    (hzero : ∀ k < n + m, iteratedDeriv k (quasiPoly Q0 Qtau τ) 0 = 0) :
    Q0 = 0 ∧ Qtau = 0 := by
  let h : ℂ → ℂ := fun w => Complex.exp ((τ : ℂ) * w) * evalC Q0 w + evalC Qtau w
  have hh_eq : h = fun w => Complex.exp ((τ : ℂ) * w) * quasiPoly Q0 Qtau τ w := by
    ext w
    dsimp only [h, quasiPoly]
    rw [mul_add, ← mul_assoc, ← Complex.exp_add]
    simp
  have hexp_cd : ContDiff ℂ ∞ (fun w : ℂ => Complex.exp ((τ : ℂ) * w)) :=
    Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hqp_cd : ContDiff ℂ ∞ (quasiPoly Q0 Qtau τ) :=
    (contDiff_evalC Q0).add ((Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul
      (contDiff_evalC Qtau))
  have hh_zero : ∀ k < n + m, iteratedDeriv k h 0 = 0 := by
    intro k hk
    rw [hh_eq, iteratedDeriv_fun_mul (hexp_cd.contDiffAt.of_le (nat_le_infty k))
      (hqp_cd.contDiffAt.of_le (nat_le_infty k))]
    apply Finset.sum_eq_zero; intro i hi
    have : k - i < n + m := by have := Finset.mem_range_succ_iff.mp hi; omega
    rw [hzero (k - i) this, mul_zero]
  let L : Polynomial ℝ → Polynomial ℝ := fun p => derivative p + C τ * p
  have hiter_exp : ∀ (r : ℕ) (p : Polynomial ℝ),
      iteratedDeriv r (fun w => Complex.exp ((τ : ℂ) * w) * evalC p w) =
        fun w => Complex.exp ((τ : ℂ) * w) * evalC (L^[r] p) w := by
    intro r
    induction r with
    | zero => intro p; simp
    | succ r ih =>
      intro p
      rw [Function.iterate_succ_apply, iteratedDeriv_succ, ih]
      ext w
      have he : HasDerivAt (fun s : ℂ => Complex.exp ((τ : ℂ) * s))
          ((τ : ℂ) * Complex.exp ((τ : ℂ) * w)) w := by
        simpa [mul_comm] using ((hasDerivAt_id w).const_mul (τ : ℂ)).cexp
      have hp := hasDerivAt_evalC (L^[r] p) w
      have hmul_d : HasDerivAt (fun s : ℂ => Complex.exp ((τ : ℂ) * s) * evalC (L^[r] p) s)
          (((τ : ℂ) * Complex.exp ((τ : ℂ) * w)) * evalC (L^[r] p) w +
            Complex.exp ((τ : ℂ) * w) * evalC (derivative (L^[r] p)) w) w := he.mul hp
      rw [hmul_d.deriv]
      have hcomm : L^[r] (L p) = L (L^[r] p) := by
        rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
      rw [hcomm]
      dsimp only [L]
      rw [evalC_add, evalC_smul]; ring
  have hh_iter : ∀ r : ℕ, iteratedDeriv r h =
      fun w => Complex.exp ((τ : ℂ) * w) * evalC (L^[r] Q0) w +
        evalC (derivative^[r] Qtau) w := by
    intro r
    ext w
    dsimp only [h]
    rw [iteratedDeriv_fun_add
      ((hexp_cd.mul (contDiff_evalC Q0)).contDiffAt.of_le (nat_le_infty r))
      ((contDiff_evalC Qtau).contDiffAt.of_le (nat_le_infty r))]
    have h1 := congrFun (hiter_exp r Q0) w
    rw [h1, iteratedDeriv_evalC]
  have hQtau_m : derivative^[m] Qtau = 0 := iterate_deriv_eq_zero_of_coeff_zero hQtau
  have hLm_zero : ∀ k < n, iteratedDeriv k (evalC (L^[m] Q0)) 0 = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      have htot : iteratedDeriv k (iteratedDeriv m h) 0 = 0 := by
        rw [iteratedDeriv_iteratedDeriv]
        exact hh_zero (k + m) (by omega)
      have hhm : iteratedDeriv m h = fun w => Complex.exp ((τ : ℂ) * w) * evalC (L^[m] Q0) w := by
        rw [hh_iter m, hQtau_m]; ext w; simp [evalC_zero]
      rw [hhm, iteratedDeriv_fun_mul (hexp_cd.contDiffAt.of_le (nat_le_infty k))
        ((contDiff_evalC (L^[m] Q0)).contDiffAt.of_le (nat_le_infty k))] at htot
      rw [Finset.sum_eq_single 0] at htot
      · simpa using htot
      · intro i hi hne
        have hi_le : i ≤ k := Finset.mem_range_succ_iff.mp hi
        have hlt : k - i < k := by omega
        rw [ih (k - i) hlt (by omega), mul_zero]
      · intro h0; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ k)) h0
  have hL_deg : ∀ p : Polynomial ℝ, (∀ k, n ≤ k → p.coeff k = 0) →
      ∀ k, n ≤ k → (L p).coeff k = 0 := by
    intro p hp k hk
    dsimp only [L]
    rw [Polynomial.coeff_add, Polynomial.coeff_derivative, Polynomial.coeff_C_mul,
      hp (k + 1) (by omega), hp k hk]
    ring
  have hLm_deg : ∀ r k, n ≤ k → (L^[r] Q0).coeff k = 0 := by
    intro r
    induction r with
    | zero => exact hQ0
    | succ r ih => intro k hk; rw [Function.iterate_succ_apply']; exact hL_deg _ ih k hk
  have hLm_eq : L^[m] Q0 = 0 := by
    ext k
    rw [Polynomial.coeff_zero]
    by_cases hk : k < n
    · have := hLm_zero k hk
      rw [iteratedDeriv_evalC, show (0 : ℂ) = ((0 : ℝ) : ℂ) by norm_num,
        evalC_ofReal, eval_iterated_deriv_zero_eq_coeff] at this
      have hr : (k.factorial : ℝ) * (L^[m] Q0).coeff k = 0 := by exact_mod_cast this
      exact (mul_eq_zero.mp hr).resolve_left (by positivity)
    · exact hLm_deg m k (le_of_not_gt hk)
  have hL_inj : ∀ p : Polynomial ℝ, L p = 0 → p = 0 := by
    intro p hp
    by_contra hne
    have hcoeff := congrArg (fun q : Polynomial ℝ => q.coeff p.natDegree) hp
    dsimp only [L] at hcoeff
    rw [Polynomial.coeff_add, Polynomial.coeff_derivative, Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self _), zero_mul, zero_add,
      Polynomial.coeff_zero] at hcoeff
    exact Polynomial.leadingCoeff_ne_zero.mpr hne ((mul_eq_zero.mp hcoeff).resolve_left hτ.ne')
  have hiter_inj : ∀ r : ℕ, ∀ p : Polynomial ℝ, L^[r] p = 0 → p = 0 := by
    intro r
    induction r with
    | zero => intro p hp; exact hp
    | succ r ih =>
      intro p hp
      rw [Function.iterate_succ_apply] at hp
      exact hL_inj p (ih (L p) hp)
  have hQ0_eq : Q0 = 0 := hiter_inj m Q0 hLm_eq
  have hQtau_eq : Qtau = 0 := by
    ext k
    rw [Polynomial.coeff_zero]
    by_cases hk : k < m
    · have htot := hh_zero k (by omega)
      have heq : h = evalC Qtau := by ext w; simp [h, hQ0_eq, evalC_zero]
      rw [heq, iteratedDeriv_evalC, show (0 : ℂ) = ((0 : ℝ) : ℂ) by norm_num,
        evalC_ofReal, eval_iterated_deriv_zero_eq_coeff] at htot
      have hr : (k.factorial : ℝ) * Qtau.coeff k = 0 := by exact_mod_cast htot
      exact (mul_eq_zero.mp hr).resolve_left (by positivity)
    · exact hQtau k (le_of_not_gt hk)
  exact ⟨hQ0_eq, hQtau_eq⟩

-- Derivative of (X - a)^r * g at a
private lemma eval_iter_deriv_pow_mul_zero_lt {r k : ℕ} {g : Polynomial ℝ} {a : ℝ}
    (hk : k < r) : (derivative^[k] ((X - C a) ^ r * g)).eval a = 0 := by
  have heq : ∀ z : ℂ, evalC ((X - C a) ^ r * g) z = (z - (a : ℂ)) ^ r * evalC g z := by
    intro z; simp [evalC_mul, evalC_pow, evalC_sub, evalC_X, evalC_C]
  have h1 := iteratedDeriv_pow_mul_lt (N := r) (k := k) (lam0 := (a : ℂ)) hk (contDiff_evalC g)
  have hfun : evalC ((X - C a) ^ r * g) = fun z => (z - (a : ℂ)) ^ r * evalC g z := funext heq
  rw [← hfun, iteratedDeriv_evalC, evalC_ofReal] at h1
  exact_mod_cast h1

private lemma eval_iter_deriv_pow_mul_eq {r : ℕ} {g : Polynomial ℝ} {a : ℝ} :
    (derivative^[r] ((X - C a) ^ r * g)).eval a = (r.factorial : ℝ) * g.eval a := by
  have heq : ∀ z : ℂ, evalC ((X - C a) ^ r * g) z = (z - (a : ℂ)) ^ r * evalC g z := by
    intro z; simp [evalC_mul, evalC_pow, evalC_sub, evalC_X, evalC_C]
  have h1 := iteratedDeriv_pow_mul_eq (N := r) (lam0 := (a : ℂ)) (contDiff_evalC g)
  have hfun : evalC ((X - C a) ^ r * g) = fun z => (z - (a : ℂ)) ^ r * evalC g z := funext heq
  rw [← hfun, iteratedDeriv_evalC, evalC_ofReal, evalC_ofReal] at h1
  exact_mod_cast h1

-- Representation of integralDelta as a retarded quasipolynomial
private lemma integralDelta_as_quasipoly {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (τ lam0 A : ℝ) (hτ : 0 < τ) :
    ∃ (P0 Ptau : Polynomial ℝ), P0.Monic ∧ P0.natDegree = n ∧
      (∀ k, m < k → Ptau.coeff k = 0) ∧
      Ptau.coeff m = (-1 : ℝ) ^ n * τ ^ (m - n : ℤ) *
        ((n - 1).factorial : ℝ) / ((m - 1).factorial : ℝ) * (1 - A) * Real.exp (τ * lam0) ∧
      (∀ lam : ℂ, integralDelta n m τ lam0 A lam = quasiPoly P0 Ptau τ lam) := by
  let p : Polynomial ℝ := X ^ (m - 1) * (1 - X) ^ (n - 1) * (1 - C A * X)
  have hp_eval : ∀ t : ℝ, evalC p (t : ℂ) =
      (t : ℂ) ^ (m - 1) * (1 - (t : ℂ)) ^ (n - 1) * (1 - (A : ℂ) * (t : ℂ)) := by
    intro t
    simp [p, evalC, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
      Polynomial.eval₂_X, Polynomial.eval₂_C]
  have hp_deg : p.natDegree ≤ n + m - 1 := by
    have h1 : (X ^ (m - 1) : Polynomial ℝ).natDegree ≤ m - 1 := by
      simp
    have h2 : ((1 - X : Polynomial ℝ) ^ (n - 1)).natDegree ≤ n - 1 := by
      calc ((1 - X : Polynomial ℝ) ^ (n - 1)).natDegree
          ≤ (n - 1) * (1 - X : Polynomial ℝ).natDegree := Polynomial.natDegree_pow_le
        _ ≤ (n - 1) * 1 := Nat.mul_le_mul_left _ (by
            have : (1 - X : Polynomial ℝ).natDegree ≤ max (1 : Polynomial ℝ).natDegree X.natDegree :=
              Polynomial.natDegree_sub_le _ _
            simpa using this)
        _ = n - 1 := mul_one _
    have h3 : (1 - C A * X : Polynomial ℝ).natDegree ≤ 1 := by
      calc (1 - C A * X : Polynomial ℝ).natDegree
          ≤ max (1 : Polynomial ℝ).natDegree (C A * X).natDegree := Polynomial.natDegree_sub_le _ _
        _ ≤ max 0 1 := max_le_max (by simp) (by
            calc (C A * X).natDegree ≤ (C A).natDegree + X.natDegree := Polynomial.natDegree_mul_le
              _ ≤ 0 + 1 := add_le_add (by simp) (by simp))
        _ = 1 := by norm_num
    have h4 := Polynomial.natDegree_mul_le (p := (X ^ (m - 1) * (1 - X) ^ (n - 1) : Polynomial ℝ)) (q := (1 - C A * X : Polynomial ℝ))
    have h5 := Polynomial.natDegree_mul_le (p := (X ^ (m - 1) : Polynomial ℝ)) (q := ((1 - X : Polynomial ℝ) ^ (n - 1)))
    dsimp only [p]
    omega
  have hp0_lt : ∀ r < m - 1, (derivative^[r] p).eval 0 = 0 := by
    intro r hr
    have hpeq : p = (X - C 0) ^ (m - 1) * ((1 - X) ^ (n - 1) * (1 - C A * X)) := by
      simp [p, mul_assoc]
    rw [hpeq]
    exact eval_iter_deriv_pow_mul_zero_lt hr
  have hp0_eq : (derivative^[m - 1] p).eval 0 = ((m - 1).factorial : ℝ) := by
    have hpeq : p = (X - C 0) ^ (m - 1) * ((1 - X) ^ (n - 1) * (1 - C A * X)) := by
      simp [p, mul_assoc]
    rw [hpeq, eval_iter_deriv_pow_mul_eq]
    simp
  have hp1_lt : ∀ r < n - 1, (derivative^[r] p).eval 1 = 0 := by
    intro r hr
    have hpeq : p = (X - C 1) ^ (n - 1) * (C ((-1 : ℝ) ^ (n - 1)) * (X ^ (m - 1) * (1 - C A * X))) := by
      have hneg : (1 - X : Polynomial ℝ) ^ (n - 1) = C ((-1 : ℝ) ^ (n - 1)) * (X - C 1) ^ (n - 1) := by
        rw [show (1 - X : Polynomial ℝ) = C (-1 : ℝ) * (X - C 1) by simp, mul_pow, ← map_pow]
      dsimp only [p]; rw [hneg]; ring
    rw [hpeq]
    exact eval_iter_deriv_pow_mul_zero_lt hr
  have hp1_eq : (derivative^[n - 1] p).eval 1 =
      (-1 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ) * (1 - A) := by
    have hpeq : p = (X - C 1) ^ (n - 1) * (C ((-1 : ℝ) ^ (n - 1)) * (X ^ (m - 1) * (1 - C A * X))) := by
      have hneg : (1 - X : Polynomial ℝ) ^ (n - 1) = C ((-1 : ℝ) ^ (n - 1)) * (X - C 1) ^ (n - 1) := by
        rw [show (1 - X : Polynomial ℝ) = C (-1 : ℝ) * (X - C 1) by simp, mul_pow, ← map_pow]
      dsimp only [p]; rw [hneg]; ring
    rw [hpeq, eval_iter_deriv_pow_mul_eq]
    simp; ring
  let c0 : ℕ → ℝ := fun j =>
    (τ ^ ((j : ℤ) - (n : ℤ)) / ((m - 1).factorial : ℝ)) * (derivative^[n + m - 1 - j] p).eval 0
  let c1 : ℕ → ℝ := fun j =>
    (τ ^ ((j : ℤ) - (n : ℤ)) / ((m - 1).factorial : ℝ)) * (derivative^[n + m - 1 - j] p).eval 1
  let P0 : Polynomial ℝ := ∑ j ∈ Finset.range (n + 1), C (c0 j) * (X - C lam0) ^ j
  let Ptau : Polynomial ℝ :=
    C (-Real.exp (τ * lam0)) * ∑ j ∈ Finset.range (m + 1), C (c1 j) * (X - C lam0) ^ j
  have hP0_deg_le : P0.natDegree ≤ n := by
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro j hj
    have hj_le : j ≤ n := Finset.mem_range_succ_iff.mp hj
    calc (C (c0 j) * (X - C lam0) ^ j).natDegree
        ≤ (C (c0 j)).natDegree + ((X - C lam0) ^ j).natDegree := Polynomial.natDegree_mul_le
      _ ≤ 0 + j * (X - C lam0).natDegree := add_le_add (by simp) Polynomial.natDegree_pow_le
      _ ≤ j * 1 := by
          have : (X - C lam0).natDegree ≤ 1 := by
            calc (X - C lam0).natDegree ≤ max X.natDegree (C lam0).natDegree :=
                Polynomial.natDegree_sub_le _ _
              _ ≤ max 1 0 := max_le_max (by simp) (by simp)
              _ = 1 := by norm_num
          simp
      _ ≤ n := by omega
  have hP0_cn : P0.coeff n = 1 := by
    dsimp only [P0]
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single n]
    · have hmon : ((X - C lam0 : Polynomial ℝ) ^ n).coeff n = 1 := by
        have hm1 : (X - C lam0 : Polynomial ℝ).Monic := Polynomial.monic_X_sub_C lam0
        have := hm1.pow n
        rw [Polynomial.Monic, Polynomial.leadingCoeff,
          show ((X - C lam0 : Polynomial ℝ) ^ n).natDegree = n by
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]] at this
        exact this
      rw [Polynomial.coeff_C_mul, hmon, mul_one]
      dsimp only [c0]
      have hidx : n + m - 1 - n = m - 1 := by omega
      rw [hidx, hp0_eq, sub_self, zpow_zero, one_div,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))]
    · intro j hj hne
      have hj_lt : j < n := lt_of_le_of_ne (Finset.mem_range_succ_iff.mp hj) hne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt]
      · simp
      · calc ((X - C lam0 : Polynomial ℝ) ^ j).natDegree
            ≤ j * (X - C lam0).natDegree := Polynomial.natDegree_pow_le
          _ ≤ j * 1 := Nat.mul_le_mul_left j (by rw [Polynomial.natDegree_X_sub_C])
          _ < n := by omega
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) h
  have hP0_deg : P0.natDegree = n :=
    le_antisymm hP0_deg_le (Polynomial.le_natDegree_of_ne_zero (by rw [hP0_cn]; norm_num))
  have hP0_monic : P0.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hP0_deg, hP0_cn]
  have hPtau_deg_le : ∀ k, m < k → Ptau.coeff k = 0 := by
    intro k hk
    dsimp only [Ptau]
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
    have : ∑ j ∈ Finset.range (m + 1), (C (c1 j) * (X - C lam0) ^ j).coeff k = 0 := by
      apply Finset.sum_eq_zero; intro j hj
      have hj_le : j ≤ m := Finset.mem_range_succ_iff.mp hj
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt]
      · simp
      · rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]; omega
    rw [this, mul_zero]
  have hPtau_cm : Ptau.coeff m = (-1 : ℝ) ^ n * τ ^ (m - n : ℤ) *
      ((n - 1).factorial : ℝ) / ((m - 1).factorial : ℝ) * (1 - A) * Real.exp (τ * lam0) := by
    dsimp only [Ptau]
    rw [Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff, Finset.sum_eq_single m]
    · have hmon : ((X - C lam0 : Polynomial ℝ) ^ m).coeff m = 1 := by
        have hm1 : (X - C lam0 : Polynomial ℝ).Monic := Polynomial.monic_X_sub_C lam0
        have := hm1.pow m
        rw [Polynomial.Monic, Polynomial.leadingCoeff,
          show ((X - C lam0 : Polynomial ℝ) ^ m).natDegree = m by
            rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]] at this
        exact this
      rw [Polynomial.coeff_C_mul, hmon, mul_one]
      dsimp only [c1]
      have hidx : n + m - 1 - m = n - 1 := by omega
      rw [hidx, hp1_eq]
      have hneg : -((-1 : ℝ) ^ (n - 1)) = (-1 : ℝ) ^ n := by
        conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
        ring
      rw [show (m : ℤ) - (n : ℤ) = (m - n : ℤ) from rfl]
      calc -Real.exp (τ * lam0) *
            (τ ^ (m - n : ℤ) / ((m - 1).factorial : ℝ) *
              ((-1 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ) * (1 - A)))
          = (-((-1 : ℝ) ^ (n - 1))) * τ ^ (m - n : ℤ) *
              ((n - 1).factorial : ℝ) / ((m - 1).factorial : ℝ) * (1 - A) * Real.exp (τ * lam0) := by
              ring
        _ = (-1 : ℝ) ^ n * τ ^ (m - n : ℤ) *
              ((n - 1).factorial : ℝ) / ((m - 1).factorial : ℝ) * (1 - A) * Real.exp (τ * lam0) := by
              rw [hneg]
    · intro j hj hne
      have hj_lt : j < m := lt_of_le_of_ne (Finset.mem_range_succ_iff.mp hj) hne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt]
      · simp
      · rw [Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]; omega
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h
  have hmatch_ne : ∀ lam : ℂ, lam ≠ (lam0 : ℂ) →
      integralDelta n m τ lam0 A lam = quasiPoly P0 Ptau τ lam := by
    intro lam hne
    set z : ℂ := (τ : ℂ) * (lam - (lam0 : ℂ))
    have hz : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hτ.ne') (sub_ne_zero.mpr hne)
    have hrew : ∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ (m - 1) * (1 - (t : ℂ)) ^ (n - 1) * (1 - (A : ℂ) * (t : ℂ)) *
          Complex.exp (-(t : ℂ) * (τ : ℂ) * (lam - (lam0 : ℂ))) =
        ∫ t in (0 : ℝ)..1, evalC p (t : ℂ) * Complex.exp (-z * (t : ℂ)) := by
      congr 1; ext t; rw [hp_eval]; congr 2; dsimp only [z]; ring
    dsimp only [integralDelta]
    rw [hrew, integral_poly_exp p z hz]
    have hpad : ∑ k ∈ Finset.range (p.natDegree + 1),
        (evalC (derivative^[k] p) 0 - evalC (derivative^[k] p) 1 * Complex.exp (-z)) / z ^ (k + 1) =
        ∑ k ∈ Finset.range (n + m),
        (evalC (derivative^[k] p) 0 - evalC (derivative^[k] p) 1 * Complex.exp (-z)) / z ^ (k + 1) := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k _ hk
      have hgt : p.natDegree < k := by rw [Finset.mem_range] at hk; omega
      rw [iterate_deriv_eq_zero_of_natDegree_lt hgt]; simp [evalC_zero]
    rw [hpad, Finset.mul_sum]
    have hrev : ∑ k ∈ Finset.range (n + m),
        ((τ : ℂ) ^ m * (lam - (lam0 : ℂ)) ^ (n + m) / ((m - 1).factorial : ℂ)) *
          ((evalC (derivative^[k] p) 0 - evalC (derivative^[k] p) 1 * Complex.exp (-z)) / z ^ (k + 1)) =
        ∑ j ∈ Finset.range (n + m),
          ((c0 j : ℂ) * (lam - (lam0 : ℂ)) ^ j -
            Complex.exp (-z) * ((c1 j : ℂ) * (lam - (lam0 : ℂ)) ^ j)) := by
      rw [← Finset.sum_range_reflect]
      apply Finset.sum_congr rfl; intro j hj
      have hj_lt : j < n + m := Finset.mem_range.mp hj
      have hidx : n + m - 1 - j + 1 = n + m - j := by omega
      rw [hidx]
      have hzpow : z ^ (n + m - j) = (τ : ℂ) ^ (n + m - j) * (lam - (lam0 : ℂ)) ^ (n + m - j) :=
        mul_pow _ _ _
      have hlam_eq : (lam - (lam0 : ℂ)) ^ (n + m) = (lam - (lam0 : ℂ)) ^ j * (lam - (lam0 : ℂ)) ^ (n + m - j) := by
        rw [← pow_add]; congr 1; omega
      have htau_eq : (τ : ℂ) ^ m / (τ : ℂ) ^ (n + m - j) = ((τ ^ ((j : ℤ) - (n : ℤ)) : ℝ) : ℂ) := by
        push_cast
        have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
        rw [← zpow_natCast (τ : ℂ) m, ← zpow_natCast (τ : ℂ) (n + m - j), ← zpow_sub₀ hτc]
        congr 1; omega
      rw [hzpow, hlam_eq]
      have hne_l : (lam - (lam0 : ℂ)) ^ (n + m - j) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hne)
      have hne_t : (τ : ℂ) ^ (n + m - j) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hτ.ne')
      have hne_f : (((m - 1).factorial : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have he0 : evalC (derivative^[n + m - 1 - j] p) 0 =
          (((derivative^[n + m - 1 - j] p).eval 0 : ℝ) : ℂ) := by
        simpa using evalC_ofReal (derivative^[n + m - 1 - j] p) 0
      have he1 : evalC (derivative^[n + m - 1 - j] p) 1 =
          (((derivative^[n + m - 1 - j] p).eval 1 : ℝ) : ℂ) := by
        simpa using evalC_ofReal (derivative^[n + m - 1 - j] p) 1
      rw [he0, he1]
      dsimp only [c0, c1]
      have htau_eq' : ((τ ^ ((j : ℤ) - (n : ℤ)) : ℝ) : ℂ) = (τ : ℂ) ^ m / (τ : ℂ) ^ (n + m - j) :=
        htau_eq.symm
      rw [Complex.ofReal_mul, Complex.ofReal_div, htau_eq',
        Complex.ofReal_mul, Complex.ofReal_div, htau_eq']
      push_cast
      field_simp [hne_l, hne_t, hne_f]
    rw [hrev, Finset.sum_sub_distrib]
    have hs0 : ∑ j ∈ Finset.range (n + m), (c0 j : ℂ) * (lam - (lam0 : ℂ)) ^ j = evalC P0 lam := by
      have hsub : ∑ j ∈ Finset.range (n + m), (c0 j : ℂ) * (lam - (lam0 : ℂ)) ^ j =
          ∑ j ∈ Finset.range (n + 1), (c0 j : ℂ) * (lam - (lam0 : ℂ)) ^ j := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro j hj hnot
        have hj_gt : n < j := by rw [Finset.mem_range] at hnot; omega
        have hj_lt : j < n + m := Finset.mem_range.mp hj
        simp [c0, hp0_lt (n + m - 1 - j) (by omega)]
      rw [hsub]
      simp [P0, evalC, Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow, Polynomial.eval₂_sub,
        Polynomial.eval₂_X, Polynomial.eval₂_C]
    have hs1 : ∑ j ∈ Finset.range (n + m),
        Complex.exp (-z) * ((c1 j : ℂ) * (lam - (lam0 : ℂ)) ^ j) =
        -(Complex.exp (-(τ : ℂ) * lam) * evalC Ptau lam) := by
      rw [← Finset.mul_sum]
      have hsub : ∑ j ∈ Finset.range (n + m), (c1 j : ℂ) * (lam - (lam0 : ℂ)) ^ j =
          ∑ j ∈ Finset.range (m + 1), (c1 j : ℂ) * (lam - (lam0 : ℂ)) ^ j := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro j hj hnot
        have hj_gt : m < j := by rw [Finset.mem_range] at hnot; omega
        have hj_lt : j < n + m := Finset.mem_range.mp hj
        simp [c1, hp1_lt (n + m - 1 - j) (by omega)]
      rw [hsub]
      simp only [Ptau, evalC, Polynomial.eval₂_mul, Polynomial.eval₂_C,
        Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow,
        Polynomial.eval₂_sub, Polynomial.eval₂_X, Complex.ofRealHom_eq_coe]
      have hexp : Complex.exp (-z) = Complex.exp (-(τ : ℂ) * lam) * Complex.exp ((τ * lam0 : ℝ) : ℂ) := by
        rw [← Complex.exp_add]; congr 1; dsimp only [z]; push_cast; ring
      rw [hexp]; push_cast; ring
    rw [hs0, hs1]; dsimp only [quasiPoly]; ring
  have hmatch : ∀ lam : ℂ, integralDelta n m τ lam0 A lam = quasiPoly P0 Ptau τ lam := by
    intro lam
    by_cases hne : lam = (lam0 : ℂ)
    · subst hne
      have hq_cd : Continuous (fun w : ℂ => quasiPoly P0 Ptau τ w) :=
        (contDiff_evalC P0).continuous.add
          ((Complex.continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (contDiff_evalC Ptau).continuous)
      have hI_cd : Continuous (integralDelta n m τ lam0 A) := by
        let q : ℝ → ℝ := fun t => t ^ (m - 1) * (1 - t) ^ (n - 1) * (1 - A * t)
        have hq : ContinuousOn q (Icc 0 1) := by fun_prop
        have hG : Continuous (fun w : ℂ => ∫ t in (0 : ℝ)..1,
            (q t : ℂ) * Complex.exp (-(τ : ℂ) * (t : ℂ) * (w - (lam0 : ℂ)))) :=
          (contDiff_integral_exp q hq (-(τ : ℂ))).continuous.comp
            (continuous_id.sub continuous_const)
        have heq : integralDelta n m τ lam0 A = fun w =>
            ((τ : ℂ) ^ m * (w - (lam0 : ℂ)) ^ (n + m) / ((m - 1).factorial : ℂ)) *
              ∫ t in (0 : ℝ)..1, (q t : ℂ) * Complex.exp (-(τ : ℂ) * (t : ℂ) * (w - (lam0 : ℂ))) := by
          ext w; dsimp only [integralDelta]; congr 2; ext t; dsimp only [q]; push_cast; ring
        rw [heq]
        exact (continuous_const.mul ((continuous_id.sub continuous_const).pow _) |>.div_const _).mul hG
      let seq : ℕ → ℂ := fun k => (lam0 : ℂ) + (1 / ((k + 1 : ℕ) : ℂ))
      have hlim : Tendsto seq atTop (nhds (lam0 : ℂ)) := by
        have h1 : Tendsto (fun k : ℕ => (1 : ℂ) / ((k + 1 : ℕ) : ℂ)) atTop (nhds 0) := by
          have hr : Tendsto (fun k : ℕ => (1 : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (nhds 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat.congr fun k => by push_cast; rfl
          exact ((Complex.continuous_ofReal.tendsto 0).comp hr).congr fun k => by
            dsimp only [Function.comp_apply]; push_cast; rfl
        simpa [seq] using h1.const_add (lam0 : ℂ)
      have hL : Tendsto (fun k => integralDelta n m τ lam0 A (seq k)) atTop
          (nhds (integralDelta n m τ lam0 A (lam0 : ℂ))) := (hI_cd.tendsto _).comp hlim
      have hR : Tendsto (fun k => quasiPoly P0 Ptau τ (seq k)) atTop
          (nhds (quasiPoly P0 Ptau τ (lam0 : ℂ))) := (hq_cd.tendsto _).comp hlim
      have heq_s : (fun k => integralDelta n m τ lam0 A (seq k)) =
          (fun k => quasiPoly P0 Ptau τ (seq k)) := by
        ext k; apply hmatch_ne
        dsimp only [seq]
        intro h0
        have : (1 : ℂ) / ((k + 1 : ℕ) : ℂ) = 0 := by linear_combination h0
        have hne_c : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        exact one_ne_zero ((div_eq_zero_iff.mp this).resolve_right hne_c)
      rw [heq_s] at hL
      exact tendsto_nhds_unique hL hR
    · exact hmatch_ne lam hne
  exact ⟨P0, Ptau, hP0_monic, hP0_deg, hPtau_deg_le, hPtau_cm, hmatch⟩

-- Beta integral scaled to integralDelta derivative at lam0
private lemma integralDelta_derivs {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (τ lam0 A : ℝ) :
    (∀ k < n + m, iteratedDeriv k (integralDelta n m τ lam0 A) (lam0 : ℂ) = 0) ∧
    iteratedDeriv (n + m) (integralDelta n m τ lam0 A) (lam0 : ℂ) =
      ((τ : ℂ) ^ m * ((n - 1).factorial : ℂ) *
        (((n + m : ℕ) : ℂ) - (A : ℂ) * (m : ℂ))) := by
  let q : ℝ → ℝ := fun t => t ^ (m - 1) * (1 - t) ^ (n - 1) * (1 - A * t)
  have hq : ContinuousOn q (Icc 0 1) := by fun_prop
  let G : ℂ → ℂ := fun w =>
    ((τ : ℂ) ^ m / ((m - 1).factorial : ℂ)) *
      ∫ t in (0 : ℝ)..1, (q t : ℂ) * Complex.exp (-(τ : ℂ) * (t : ℂ) * (w - (lam0 : ℂ)))
  have hG_cd : ContDiff ℂ ∞ G :=
    contDiff_const.mul ((contDiff_integral_exp q hq (-(τ : ℂ))).comp
      (contDiff_id.sub contDiff_const))
  have heq : integralDelta n m τ lam0 A = fun w => (w - (lam0 : ℂ)) ^ (n + m) * G w := by
    ext w; dsimp only [integralDelta, G]
    have : (fun t : ℝ => (t : ℂ) ^ (m - 1) * (1 - (t : ℂ)) ^ (n - 1) * (1 - (A : ℂ) * (t : ℂ)) *
        Complex.exp (-(t : ℂ) * (τ : ℂ) * (w - (lam0 : ℂ)))) =
        fun t : ℝ => (q t : ℂ) * Complex.exp (-(τ : ℂ) * (t : ℂ) * (w - (lam0 : ℂ))) := by
      ext t; dsimp only [q]; push_cast; ring
    rw [this]; ring
  rw [heq]
  refine ⟨fun k hk => iteratedDeriv_pow_mul_lt hk hG_cd, ?_⟩
  rw [iteratedDeriv_pow_mul_eq hG_cd]
  dsimp only [G]
  simp only [sub_self, mul_zero, Complex.exp_zero, mul_one, intervalIntegral.integral_ofReal]
  have hbeta : ∫ t in (0 : ℝ)..1, q t =
      ((1 - A) * (((m - 1).factorial * (n - 1).factorial : ℝ) / ((m - 1 + (n - 1) + 1).factorial : ℝ)) +
        A * (((m - 1).factorial * n.factorial : ℝ) / ((m - 1 + n + 1).factorial : ℝ))) := by
    have hq_rew : ∀ t : ℝ, q t =
        (1 - A) * (t ^ (m - 1) * (1 - t) ^ (n - 1)) + A * (t ^ (m - 1) * (1 - t) ^ n) := by
      intro t; dsimp only [q]
      rw [show (1 - t) ^ n = (1 - t) ^ (n - 1) * (1 - t) by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]]
      ring
    simp_rw [hq_rew]
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun t : ℝ => (1 - A) * (t ^ (m - 1) * (1 - t) ^ (n - 1))).intervalIntegrable
        (μ := volume) 0 1)
      ((by fun_prop : Continuous fun t : ℝ => A * (t ^ (m - 1) * (1 - t) ^ n)).intervalIntegrable
        (μ := volume) 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      beta_int (m - 1) (n - 1), beta_int (m - 1) n]
  rw [hbeta]
  have h1 : m - 1 + (n - 1) + 1 = n + m - 1 := by omega
  have h2 : m - 1 + n + 1 = n + m := by omega
  rw [h1, h2]
  have hf_nm : ((n + m).factorial : ℝ) = (n + m : ℝ) * ((n + m - 1).factorial : ℝ) := by
    conv_lhs => rw [show n + m = (n + m - 1) + 1 by omega, Nat.factorial_succ]
    push_cast; rw [show ((n + m - 1 : ℕ) : ℝ) + 1 = (n + m : ℝ) by
      exact_mod_cast (show n + m - 1 + 1 = n + m by omega)]
  have hf_n : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega, Nat.factorial_succ]
    push_cast; rw [show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by
      exact_mod_cast (show n - 1 + 1 = n by omega)]
  have hreal : ((n + m).factorial : ℝ) *
      ((τ ^ m / ((m - 1).factorial : ℝ)) *
        ((1 - A) * (((m - 1).factorial * (n - 1).factorial : ℝ) / ((n + m - 1).factorial : ℝ)) +
          A * (((m - 1).factorial * n.factorial : ℝ) / ((n + m).factorial : ℝ)))) =
      τ ^ m * ((n - 1).factorial : ℝ) * ((n + m : ℝ) - A * (m : ℝ)) := by
    rw [hf_nm, hf_n]
    have hm1 : ((m - 1).factorial : ℝ) ≠ 0 := by positivity
    have hnm1 : ((n + m - 1).factorial : ℝ) ≠ 0 := by positivity
    have hnm_pos : (n + m : ℝ) ≠ 0 := by positivity
    field_simp [hm1, hnm1, hnm_pos]; ring
  exact_mod_cast hreal

-- (4) Kummer-type factorization (eq. Delta-F)
private lemma delta_kummer_eq :
    ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m → ∀ (τ lam0 A : ℝ) (lam : ℂ),
      let z : ℂ := -(τ : ℂ) * (lam - (lam0 : ℂ))
      let α : ℂ := (1 - (A : ℂ)) * ((n - 1).factorial : ℂ) / ((n + m - 1).factorial : ℂ)
      let β : ℂ := (A : ℂ) * (n.factorial : ℂ) / ((n + m).factorial : ℂ)
      integralDelta n m τ lam0 A lam =
        (τ : ℂ) ^ m * (lam - (lam0 : ℂ)) ^ (n + m) *
          (α * kummerNat m (n + m) z + β * kummerNat m (n + m + 1) z) := by
  intro n m hn hm τ lam0 A lam z α β
  have hasc_pos : ∀ (a k : ℕ), 0 < a → 0 < a.ascFactorial k := by
    intro a k ha
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.ascFactorial_succ]; exact Nat.mul_pos (by omega) ih
  have hasc_fac : ∀ (a k : ℕ), 1 ≤ a →
      ((a + k - 1).factorial : ℂ) = ((a - 1).factorial : ℂ) * ((a.ascFactorial k : ℕ) : ℂ) := by
    intro a k ha
    have hnat : (a + k - 1).factorial = (a - 1).factorial * a.ascFactorial k := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show a + (k + 1) - 1 = (a + k - 1) + 1 by omega, Nat.factorial_succ,
          ih, Nat.ascFactorial_succ, show a + k = (a + k - 1) + 1 by omega]
        simp only [Nat.add_sub_cancel_right]
        ring
    exact_mod_cast hnat
  have hbeta_kummer : ∀ (r : ℕ), 1 ≤ r →
      (∫ t in (0 : ℝ)..1,
        ((t ^ (m - 1) * (1 - t) ^ (r - 1) : ℝ) : ℂ) * Complex.exp (z * (t : ℂ))) =
        (((m - 1).factorial * (r - 1).factorial : ℝ) / ((m + r - 1).factorial : ℝ) : ℂ) *
          kummerNat m (m + r) z := by
    intro r hr
    let q : ℝ → ℝ := fun t => t ^ (m - 1) * (1 - t) ^ (r - 1)
    have hq : ContinuousOn q (Icc 0 1) := by fun_prop
    obtain ⟨tmax, _, htmax⟩ := isCompact_Icc.exists_isMaxOn
      (nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hq.norm
    let M : ℝ := ‖q tmax‖
    let f : ℕ → ℝ → ℂ := fun k t => (q t : ℂ) * ((z * (t : ℂ)) ^ k / (k.factorial : ℂ))
    have hsum_maj : Summable (fun k : ℕ => M * (‖z‖ ^ k / (k.factorial : ℝ))) :=
      (Real.summable_pow_div_factorial ‖z‖).mul_left M
    have hunif : TendstoUniformlyOn (fun N t => ∑ k ∈ Finset.range N, f k t)
        (fun t => (q t : ℂ) * Complex.exp (z * (t : ℂ))) atTop (Icc 0 1) := by
      have ht := tendstoUniformlyOn_tsum_nat (f := f)
        (u := fun k => M * (‖z‖ ^ k / (k.factorial : ℝ))) hsum_maj (s := Icc 0 1) (by
          intro k t ht
          dsimp only [f]
          have hqt : ‖(q t : ℂ)‖ ≤ M := by rw [Complex.norm_real]; exact htmax ht
          rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast, norm_mul,
            Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.1]
          have hpow : (‖z‖ * t) ^ k ≤ ‖z‖ ^ k := by
            apply pow_le_pow_left₀ (mul_nonneg (norm_nonneg z) ht.1)
            exact mul_le_of_le_one_right (norm_nonneg z) ht.2
          have hdiv : (‖z‖ * t) ^ k / (k.factorial : ℝ) ≤ ‖z‖ ^ k / (k.factorial : ℝ) :=
            div_le_div_of_nonneg_right hpow (Nat.cast_nonneg _)
          have hqt' : ‖q t‖ ≤ M := htmax ht
          exact mul_le_mul hqt' hdiv (div_nonneg (pow_nonneg (mul_nonneg (norm_nonneg z) ht.1) k)
            (Nat.cast_nonneg _)) (norm_nonneg (q tmax)))
      exact ht.congr_right fun t _ => by
        have he := NormedSpace.expSeries_div_hasSum_exp (z * (t : ℂ))
        rw [← Complex.exp_eq_exp_ℂ] at he
        exact (he.mul_left (q t : ℂ)).tsum_eq
    have hlim_L : Tendsto (fun N => ∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range N, f k t) atTop
        (nhds (∫ t in (0 : ℝ)..1, (q t : ℂ) * Complex.exp (z * (t : ℂ)))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      have hU := Metric.tendstoUniformlyOn_iff.mp hunif (ε / 2) (by linarith)
      rw [Filter.eventually_atTop] at hU
      obtain ⟨N0, hN0⟩ := hU
      refine ⟨N0, fun N hN => ?_⟩
      have hN' := hN0 N hN
      have hcN : ContinuousOn (fun t => ∑ k ∈ Finset.range N, f k t) (Icc 0 1) :=
        continuousOn_finsetSum _ fun k _ =>
          (Complex.continuous_ofReal.comp_continuousOn hq).mul (by fun_prop)
      have hcx : ContinuousOn (fun t => (q t : ℂ) * Complex.exp (z * (t : ℂ))) (Icc 0 1) :=
        (Complex.continuous_ofReal.comp_continuousOn hq).mul (by fun_prop)
      rw [dist_eq_norm, ← intervalIntegral.integral_sub
        (hcN.intervalIntegrable_of_Icc (μ := volume) (by norm_num))
        (hcx.intervalIntegrable_of_Icc (μ := volume) (by norm_num))]
      have hle := intervalIntegral.norm_integral_le_of_norm_le (by norm_num : (0 : ℝ) ≤ 1)
        (f := fun t => (∑ k ∈ Finset.range N, f k t) - (q t : ℂ) * Complex.exp (z * (t : ℂ)))
        (g := fun _ => ε / 2)
        (by
          filter_upwards with t ht
          have := hN' t ⟨ht.1.le, ht.2⟩
          rw [dist_eq_norm, norm_sub_rev] at this
          exact this.le)
        (intervalIntegrable_const (μ := volume))
      rw [intervalIntegral.integral_const, smul_eq_mul] at hle
      linarith
    have hterm_eq : ∀ k : ℕ, ∫ t in (0 : ℝ)..1, f k t =
        (((m - 1).factorial * (r - 1).factorial : ℝ) / ((m + r - 1).factorial : ℝ) : ℂ) *
          (((m.ascFactorial k : ℕ) : ℂ) /
            ((((m + r).ascFactorial k : ℕ) : ℂ) * ((k.factorial : ℕ) : ℂ)) * z ^ k) := by
      intro k
      have hrew : (fun t : ℝ => f k t) =
          fun t => (z ^ k / (k.factorial : ℂ)) * ((t ^ (m + k - 1) * (1 - t) ^ (r - 1) : ℝ) : ℂ) := by
        ext t; dsimp only [f, q]
        rw [mul_pow, show m + k - 1 = (m - 1) + k by omega, pow_add]; push_cast; ring
      rw [hrew, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
        beta_int (m + k - 1) (r - 1)]
      have hidx : m + k - 1 + (r - 1) + 1 = m + r + k - 1 := by omega
      rw [hidx]; push_cast
      rw [hasc_fac m k hm, hasc_fac (m + r) k (by omega)]
      have hm1 : (((m - 1).factorial : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hmr1 : (((m + r - 1).factorial : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hasc_mr : (((m + r).ascFactorial k : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (hasc_pos (m + r) k (by omega)).ne'
      have hk_ne : ((k.factorial : ℕ) : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hm1, hmr1, hasc_mr, hk_ne]
    have hsum_k : Summable (fun k : ℕ =>
        ((m.ascFactorial k : ℕ) : ℂ) /
          ((((m + r).ascFactorial k : ℕ) : ℂ) * ((k.factorial : ℕ) : ℂ)) * z ^ k) := by
      apply Summable.of_norm_bounded (g := fun k : ℕ => ‖z‖ ^ k / (k.factorial : ℝ))
        (Real.summable_pow_div_factorial ‖z‖)
      intro k
      rw [norm_mul, norm_div, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_natCast,
        Complex.norm_natCast]
      have hle_asc : (m.ascFactorial k : ℝ) ≤ ((m + r).ascFactorial k : ℝ) := by
        exact_mod_cast (by
          induction k with
          | zero => simp
          | succ k ih =>
            rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ]
            exact Nat.mul_le_mul (by omega) ih : m.ascFactorial k ≤ (m + r).ascFactorial k)
      have hrat : (m.ascFactorial k : ℝ) / ((m + r).ascFactorial k : ℝ) ≤ 1 :=
        (div_le_one (by exact_mod_cast hasc_pos (m + r) k (by omega))).mpr hle_asc
      calc (m.ascFactorial k : ℝ) / (((m + r).ascFactorial k : ℝ) * (k.factorial : ℝ)) * ‖z‖ ^ k
          = ((m.ascFactorial k : ℝ) / ((m + r).ascFactorial k : ℝ)) * (‖z‖ ^ k / (k.factorial : ℝ)) := by ring
        _ ≤ 1 * (‖z‖ ^ k / (k.factorial : ℝ)) := mul_le_mul_of_nonneg_right hrat (by positivity)
        _ = ‖z‖ ^ k / (k.factorial : ℝ) := one_mul _
    have hlim_R : Tendsto (fun N => ∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range N, f k t) atTop
        (nhds ((((m - 1).factorial * (r - 1).factorial : ℝ) / ((m + r - 1).factorial : ℝ) : ℂ) *
          kummerNat m (m + r) z)) := by
      have hpart : ∀ N, ∫ t in (0 : ℝ)..1, ∑ k ∈ Finset.range N, f k t =
          (((m - 1).factorial * (r - 1).factorial : ℝ) / ((m + r - 1).factorial : ℝ) : ℂ) *
            ∑ k ∈ Finset.range N,
              ((m.ascFactorial k : ℕ) : ℂ) /
                ((((m + r).ascFactorial k : ℕ) : ℂ) * ((k.factorial : ℕ) : ℂ)) * z ^ k := by
        intro N
        rw [intervalIntegral.integral_finsetSum (f := f) fun k _ =>
          ((Complex.continuous_ofReal.comp_continuousOn hq).mul
            (by fun_prop : ContinuousOn (fun t : ℝ => (z * (t : ℂ)) ^ k / (k.factorial : ℂ)) (Icc 0 1))).intervalIntegrable_of_Icc
            (μ := volume) (by norm_num)]
        simp_rw [hterm_eq, ← Finset.mul_sum]
      simp_rw [hpart]
      exact hsum_k.hasSum.tendsto_sum_nat.const_mul _
    exact tendsto_nhds_unique hlim_L hlim_R
  dsimp only [integralDelta]
  have hsplit : ∫ t in (0 : ℝ)..1,
      (t : ℂ) ^ (m - 1) * (1 - (t : ℂ)) ^ (n - 1) * (1 - (A : ℂ) * (t : ℂ)) *
        Complex.exp (-(t : ℂ) * (τ : ℂ) * (lam - (lam0 : ℂ))) =
      (1 - (A : ℂ)) * (∫ t in (0 : ℝ)..1,
        ((t ^ (m - 1) * (1 - t) ^ (n - 1) : ℝ) : ℂ) * Complex.exp (z * (t : ℂ))) +
      (A : ℂ) * (∫ t in (0 : ℝ)..1,
        ((t ^ (m - 1) * (1 - t) ^ (n + 1 - 1) : ℝ) : ℂ) * Complex.exp (z * (t : ℂ))) := by
    have hrew : (fun t : ℝ => (t : ℂ) ^ (m - 1) * (1 - (t : ℂ)) ^ (n - 1) *
        (1 - (A : ℂ) * (t : ℂ)) * Complex.exp (-(t : ℂ) * (τ : ℂ) * (lam - (lam0 : ℂ)))) =
        fun t => (1 - (A : ℂ)) * (((t ^ (m - 1) * (1 - t) ^ (n - 1) : ℝ) : ℂ) *
            Complex.exp (z * (t : ℂ))) +
          (A : ℂ) * (((t ^ (m - 1) * (1 - t) ^ n : ℝ) : ℂ) * Complex.exp (z * (t : ℂ))) := by
      ext t
      have hpow : (1 - (t : ℂ)) ^ n = (1 - (t : ℂ)) ^ (n - 1) * (1 - (t : ℂ)) := by
        conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      have hexp : -(t : ℂ) * (τ : ℂ) * (lam - (lam0 : ℂ)) = z * (t : ℂ) := by
        dsimp only [z]; ring
      rw [hexp]; push_cast; rw [hpow]; ring
    rw [hrew, intervalIntegral.integral_add
      ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) 0 1)
      ((by fun_prop : Continuous _).intervalIntegrable (μ := volume) 0 1),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp
  rw [hsplit, hbeta_kummer n hn, hbeta_kummer (n + 1) (by omega)]
  have hcomm1 : m + n = n + m := add_comm m n
  have hcomm2 : m + (n + 1) = n + m + 1 := by omega
  have hcomm3 : m + n - 1 = n + m - 1 := by omega
  have hcomm4 : m + (n + 1) - 1 = n + m := by omega
  rw [hcomm1, hcomm2, show n + 1 - 1 = n by omega, show n + m + 1 - 1 = n + m by omega]
  dsimp only [α, β]
  have hm1 : (((m - 1).factorial : ℕ) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  push_cast
  field_simp [hm1]

-- (5) Hille/Liouville half-plane identity (eq. proof-Hille)
private lemma hille_identity :
    ∀ (W W' W'' G : ℂ → ℂ) (z : ℂ),
      W 0 = 0 → W z = 0 →
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => W ((s : ℂ) * z)) (z * W' ((t : ℂ) * z)) t ∧
        HasDerivAt (fun s : ℝ => W' ((s : ℂ) * z)) (z * W'' ((t : ℂ) * z)) t ∧
        W'' ((t : ℂ) * z) + G ((t : ℂ) * z) * W ((t : ℂ) * z) = 0) →
      ContinuousOn (fun t : ℝ => W' ((t : ℂ) * z)) (Icc 0 1) →
      ContinuousOn (fun t : ℝ => W ((t : ℂ) * z)) (Icc 0 1) →
      ContinuousOn (fun t : ℝ => G ((t : ℂ) * z)) (Icc 0 1) →
      z.re * (∫ t in (0 : ℝ)..1, ‖W' ((t : ℂ) * z)‖ ^ 2) =
        ∫ t in (0 : ℝ)..1, ‖W ((t : ℂ) * z)‖ ^ 2 * (z * G ((t : ℂ) * z)).re ∧
      ((∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ (z * G ((t : ℂ) * z)).re) →
        (∃ t ∈ Ioo (0 : ℝ) 1, W' ((t : ℂ) * z) ≠ 0) →
        0 ≤ z.re) := by
  intro W W' W'' G z hW0 hWz hd hW'c hWc hGc
  let φ : ℝ → ℝ := fun t => (W' ((t : ℂ) * z) * starRingEnd ℂ (W ((t : ℂ) * z))).re
  let f1 : ℝ → ℝ := fun t => z.re * ‖W' ((t : ℂ) * z)‖ ^ 2
  let f2 : ℝ → ℝ := fun t => -(‖W ((t : ℂ) * z)‖ ^ 2 * (z * G ((t : ℂ) * z)).re)
  have hφd : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt φ (f1 t + f2 t) t := by
    intro t ht
    rcases hd t ht with ⟨h1, h2, hode⟩
    have hconj : HasDerivAt (fun s : ℝ => starRingEnd ℂ (W ((s : ℂ) * z)))
        (starRingEnd ℂ (z * W' ((t : ℂ) * z))) t :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t h1
    have hprod := (h2.mul hconj)
    have hre : HasDerivAt φ
        ((z * W'' ((t : ℂ) * z) * starRingEnd ℂ (W ((t : ℂ) * z)) +
          W' ((t : ℂ) * z) * starRingEnd ℂ (z * W' ((t : ℂ) * z))).re) t :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hprod
    refine hre.congr_deriv ?_
    have hW'' : W'' ((t : ℂ) * z) = -(G ((t : ℂ) * z) * W ((t : ℂ) * z)) := by
      linear_combination hode
    rw [hW'']
    have hmul_c : ∀ u : ℂ, u * starRingEnd ℂ u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      intro u; rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have ht1 : (W' ((t : ℂ) * z) * starRingEnd ℂ (z * W' ((t : ℂ) * z))).re =
        z.re * ‖W' ((t : ℂ) * z)‖ ^ 2 := by
      rw [map_mul, show W' ((t : ℂ) * z) * (starRingEnd ℂ z * starRingEnd ℂ (W' ((t : ℂ) * z))) =
        starRingEnd ℂ z * (W' ((t : ℂ) * z) * starRingEnd ℂ (W' ((t : ℂ) * z))) by ring, hmul_c]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
        Complex.ofReal_im, mul_zero, sub_zero]
    have ht2 : (z * -(G ((t : ℂ) * z) * W ((t : ℂ) * z)) * starRingEnd ℂ (W ((t : ℂ) * z))).re =
        -(‖W ((t : ℂ) * z)‖ ^ 2 * (z * G ((t : ℂ) * z)).re) := by
      rw [show z * -(G ((t : ℂ) * z) * W ((t : ℂ) * z)) * starRingEnd ℂ (W ((t : ℂ) * z)) =
        -((z * G ((t : ℂ) * z)) * (W ((t : ℂ) * z) * starRingEnd ℂ (W ((t : ℂ) * z)))) by ring,
        hmul_c]
      simp only [Complex.neg_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]; ring
    rw [Complex.add_re, ht1, ht2]; dsimp only [f1, f2]; ring
  have hf1c : ContinuousOn f1 (Icc 0 1) :=
    continuousOn_const.mul ((hW'c.norm).pow 2)
  have hf2c : ContinuousOn f2 (Icc 0 1) :=
    (((hWc.norm).pow 2).mul (Complex.continuous_re.comp_continuousOn
      (continuousOn_const.mul hGc))).neg
  have hftc : ∫ t in (0 : ℝ)..1, (f1 t + f2 t) = φ 1 - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num)
      ((Complex.continuous_re.comp_continuousOn
        (hW'c.mul (Complex.continuous_conj.comp_continuousOn hWc))))
      (fun t ht => hφd t (Ioo_subset_Icc_self ht))
      ((hf1c.add hf2c).intervalIntegrable_of_Icc (μ := volume) (by norm_num))
  rw [intervalIntegral.integral_add
    (hf1c.intervalIntegrable_of_Icc (μ := volume) (by norm_num))
    (hf2c.intervalIntegrable_of_Icc (μ := volume) (by norm_num))] at hftc
  have hφ0 : φ 0 = 0 := by simp [φ, hW0]
  have hφ1 : φ 1 = 0 := by simp [φ, hWz]
  rw [hφ0, hφ1, sub_self] at hftc
  have hid : z.re * (∫ t in (0 : ℝ)..1, ‖W' ((t : ℂ) * z)‖ ^ 2) =
      ∫ t in (0 : ℝ)..1, ‖W ((t : ℂ) * z)‖ ^ 2 * (z * G ((t : ℂ) * z)).re := by
    dsimp only [f1, f2] at hftc
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_neg] at hftc
    linarith
  refine ⟨hid, fun hGnn ⟨t0, ht0, hne⟩ => ?_⟩
  have hR_nn : 0 ≤ ∫ t in (0 : ℝ)..1, ‖W ((t : ℂ) * z)‖ ^ 2 * (z * G ((t : ℂ) * z)).re := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    apply MeasureTheory.integral_nonneg_of_ae
    rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
    have hnot1 : ∀ᵐ t ∂volume, t ≠ (1 : ℝ) := by rw [ae_iff]; simp
    filter_upwards [hnot1] with t ht1 ht
    exact mul_nonneg (sq_nonneg _) (hGnn t ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩)
  have hL_pos : 0 < ∫ t in (0 : ℝ)..1, ‖W' ((t : ℂ) * z)‖ ^ 2 := by
    have hc : ContinuousOn (fun t : ℝ => ‖W' ((t : ℂ) * z)‖ ^ 2) (Icc 0 1) :=
      (hW'c.norm).pow 2
    exact intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1) hc
      (fun t _ => sq_nonneg _) ⟨t0, Ioo_subset_Icc_self ht0, sq_pos_of_pos (norm_pos_iff.mpr hne)⟩
  nlinarith

-- Helper for pendNorm integral representation
private lemma pendNorm_integral (μ : ℝ) (z : ℂ) :
    pendNorm μ z =
      z ^ 3 * ∫ t in (0 : ℝ)..1,
        (((-1 - 2 * μ) * t ^ 2 + 2 * μ * t + 1 : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ)) := by
  let p : Polynomial ℝ := C (-1 - 2 * μ) * X ^ 2 + C (2 * μ) * X + 1
  have hpeval : ∀ t : ℝ, evalC p (t : ℂ) = (((-1 - 2 * μ) * t ^ 2 + 2 * μ * t + 1 : ℝ) : ℂ) := by
    intro t; simp [p, evalC]
  have hp1 : derivative p = C (2 * (-1 - 2 * μ)) * X + C (2 * μ) := by
    dsimp only [p]
    rw [Polynomial.derivative_add, Polynomial.derivative_add, Polynomial.derivative_C_mul,
      Polynomial.derivative_X_pow, Polynomial.derivative_C_mul, Polynomial.derivative_X,
      Polynomial.derivative_one]
    simp only [Nat.cast_ofNat, mul_one, add_zero, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
    rw [show C (-1 - 2 * μ) * (C (2 : ℝ) * X) = C (2 * (-1 - 2 * μ)) * X by
      rw [← mul_assoc, ← map_mul]; congr 2; ring]
  have hp2 : derivative (derivative p) = C (2 * (-1 - 2 * μ)) := by
    rw [hp1, Polynomial.derivative_add, Polynomial.derivative_C_mul, Polynomial.derivative_X,
      Polynomial.derivative_C]
    simp
  have hdeg : p.natDegree ≤ 2 := by
    apply Polynomial.natDegree_add_le_of_degree_le
    · apply Polynomial.natDegree_add_le_of_degree_le
      · calc (C (-1 - 2 * μ) * X ^ 2).natDegree ≤ (X ^ 2 : Polynomial ℝ).natDegree :=
            Polynomial.natDegree_C_mul_le _ _
          _ = 2 := by simp
      · calc (C (2 * μ) * X).natDegree ≤ (X : Polynomial ℝ).natDegree :=
            Polynomial.natDegree_C_mul_le _ _
          _ ≤ 2 := by simp
    · simp
  by_cases hz : z = 0
  · subst hz; simp [pendNorm]
  · simp_rw [← hpeval]
    rw [integral_poly_exp p z hz]
    have hpad : ∑ k ∈ Finset.range (p.natDegree + 1),
        (evalC (derivative^[k] p) 0 - evalC (derivative^[k] p) 1 * Complex.exp (-z)) / z ^ (k + 1) =
        ∑ k ∈ Finset.range 3,
        (evalC (derivative^[k] p) 0 - evalC (derivative^[k] p) 1 * Complex.exp (-z)) / z ^ (k + 1) := by
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k _ hk
      have hgt : p.natDegree < k := by rw [Finset.mem_range] at hk; omega
      rw [iterate_deriv_eq_zero_of_natDegree_lt hgt]; simp [evalC_zero]
    rw [hpad, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    have hd0 : derivative^[0] p = p := rfl
    have hd1 : derivative^[1] p = C (2 * (-1 - 2 * μ)) * X + C (2 * μ) := hp1
    have hd2 : derivative^[2] p = C (2 * (-1 - 2 * μ)) := by
      change derivative (derivative p) = _
      exact hp2
    rw [hd0, hd1, hd2]
    simp only [p, evalC, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one, Complex.ofRealHom_eq_coe]
    dsimp only [pendNorm]
    field_simp [hz]; push_cast; ring

-- Strict negativity of pendH for μ ∈ [-1, 0], x ≥ 0, |om| ≥ 3
private lemma pendH_neg_of_three_le {μ x om : ℝ} (hμ : μ ∈ Icc (-1 : ℝ) 0)
    (hx : 0 ≤ x) (hom : 3 ≤ |om|) : pendH μ x (om ^ 2) < 0 := by
  have hom2 : 9 ≤ om ^ 2 := by
    have : (3 : ℝ) ^ 2 ≤ |om| ^ 2 := pow_le_pow_left₀ (by norm_num) hom 2
    rw [sq_abs] at this; linarith
  have hμ1 : -1 ≤ μ := hμ.1
  have hμ2 : μ ≤ 0 := hμ.2
  have hc1 : 2 * x ^ 2 + (4 * μ + 1) * x + 4 * μ ^ 2 + 10 * μ + 4 ≥ 2 * x ^ 2 - 3 * x - 2 := by
    have h1 : 0 ≤ 4 * (μ + 1) * x := by nlinarith
    have h2 : 0 ≤ 2 * (μ + 1) * (2 * μ + 3) := by nlinarith
    nlinarith
  have hc0 : -2 * x ^ 5 + (-8 * μ - 1) * x ^ 4 -
      4 * (2 * μ + 1) * (μ - 2) * x ^ 3 + 8 * (2 * μ + 1) ^ 2 * x ^ 2 ≤
      -2 * x ^ 5 + 7 * x ^ 4 + 8 * x ^ 3 + 8 * x ^ 2 := by
    have h1 : (-8 * μ - 1) * x ^ 4 ≤ 7 * x ^ 4 := by
      have : 0 ≤ x ^ 4 := by positivity
      nlinarith
    have h2 : -(4 * (2 * μ + 1) * (μ - 2)) * x ^ 3 ≤ 8 * x ^ 3 := by
      have : 0 ≤ x ^ 3 := by positivity
      have : 0 ≤ 4 * μ * (2 * μ - 3) := by nlinarith
      nlinarith
    have h3 : 8 * (2 * μ + 1) ^ 2 * x ^ 2 ≤ 8 * x ^ 2 := by
      have : 0 ≤ x ^ 2 := by positivity
      have : (2 * μ + 1) ^ 2 ≤ 1 := by nlinarith
      nlinarith
    linarith
  have hH_le : pendH μ x (om ^ 2) ≤
      -(1 + 2 * x) * (om ^ 2) ^ 2 + (-4 * x ^ 3 + 6 * x ^ 2 + 4 * x) * om ^ 2 +
        (-2 * x ^ 5 + 7 * x ^ 4 + 8 * x ^ 3 + 8 * x ^ 2) := by
    dsimp only [pendH]
    have hm1 : -2 * x * (2 * x ^ 2 + (4 * μ + 1) * x + 4 * μ ^ 2 + 10 * μ + 4) * om ^ 2 ≤
        (-4 * x ^ 3 + 6 * x ^ 2 + 4 * x) * om ^ 2 := by
      have : 0 ≤ 2 * x * om ^ 2 := by positivity
      nlinarith
    linarith
  have hdrop : -(1 + 2 * x) * (om ^ 2) ^ 2 + (-4 * x ^ 3 + 6 * x ^ 2 + 4 * x) * om ^ 2 ≤
      -(1 + 2 * x) * 81 + (-4 * x ^ 3 + 6 * x ^ 2 + 4 * x) * 9 := by
    have hfac : (-(1 + 2 * x) * (om ^ 2) ^ 2 + (-4 * x ^ 3 + 6 * x ^ 2 + 4 * x) * om ^ 2) -
        (-(1 + 2 * x) * 81 + (-4 * x ^ 3 + 6 * x ^ 2 + 4 * x) * 9) =
        (om ^ 2 - 9) * (-(1 + 2 * x) * (om ^ 2 + 9) + (-4 * x ^ 3 + 6 * x ^ 2 + 4 * x)) := by ring
    have hneg : -(1 + 2 * x) * (om ^ 2 + 9) + (-4 * x ^ 3 + 6 * x ^ 2 + 4 * x) ≤ 0 := by
      have h1 : -(1 + 2 * x) * (om ^ 2 + 9) ≤ -(1 + 2 * x) * 18 := by nlinarith
      have h2 : 0 ≤ 4 * (x - 3 / 4) ^ 2 + 119 / 4 := by positivity
      have h3 : -4 * x ^ 3 + 6 * x ^ 2 - 32 * x - 18 =
          -x * (4 * (x - 3 / 4) ^ 2 + 119 / 4) - 18 := by ring
      nlinarith
    nlinarith
  have hcrude : -2 * x ^ 5 + 7 * x ^ 4 - 28 * x ^ 3 + 62 * x ^ 2 - 126 * x - 81 < 0 := by
    have h1 : 0 ≤ 2 * (x - 7 / 4) ^ 2 + 7 / 8 := by positivity
    have h2 : 0 ≤ 21 * (x - 31 / 21) ^ 2 + 1685 / 21 := by positivity
    have h3 : 0 ≤ x ^ 3 := by positivity
    have hid : -2 * x ^ 5 + 7 * x ^ 4 - 28 * x ^ 3 + 62 * x ^ 2 - 126 * x - 81 =
        -x ^ 3 * (2 * (x - 7 / 4) ^ 2 + 7 / 8) - x * (21 * (x - 31 / 21) ^ 2 + 1685 / 21) - 81 := by
      ring
    rw [hid]
    nlinarith
  linarith

-- Main theorem assembly
private lemma main_body :
    (∀ (p : Polynomial ℝ) (z : ℂ), z ≠ 0 →
      ∫ t in (0 : ℝ)..1, evalC p (t : ℂ) * Complex.exp (-z * (t : ℂ)) =
        ∑ k ∈ Finset.range (p.natDegree + 1),
          (evalC (derivative^[k] p) 0 -
            evalC (derivative^[k] p) 1 * Complex.exp (-z)) / z ^ (k + 1)) ∧
    (∀ (n m : ℕ), 1 ≤ n → 1 ≤ m → ∀ (τ lam0 : ℝ), 0 < τ →
      ∀ (P₀ Pτ : Polynomial ℝ), P₀.Monic → P₀.natDegree = n →
        (∀ k, m < k → Pτ.coeff k = 0) →
        ((∀ k < n + m, iteratedDeriv k (quasiPoly P₀ Pτ τ) (lam0 : ℂ) = 0) ↔
          ∃ A : ℝ, ∀ lam : ℂ, quasiPoly P₀ Pτ τ lam = integralDelta n m τ lam0 A lam) ∧
        (∀ A : ℝ,
          iteratedDeriv (n + m) (integralDelta n m τ lam0 A) (lam0 : ℂ) =
            ((τ : ℂ) ^ m * ((n - 1).factorial : ℂ) *
              (((n + m : ℕ) : ℂ) - (A : ℂ) * (m : ℂ))) ∧
          (iteratedDeriv (n + m) (integralDelta n m τ lam0 A) (lam0 : ℂ) = 0 ↔
            A = ((n + m : ℕ) : ℝ) / (m : ℝ)))) ∧
    (∀ (n m : ℕ), 1 ≤ n → 1 ≤ m → ∀ (τ lam0 A : ℝ) (lam : ℂ),
      let z : ℂ := -(τ : ℂ) * (lam - (lam0 : ℂ))
      let α : ℂ := (1 - (A : ℂ)) * ((n - 1).factorial : ℂ) / ((n + m - 1).factorial : ℂ)
      let β : ℂ := (A : ℂ) * (n.factorial : ℂ) / ((n + m).factorial : ℂ)
      integralDelta n m τ lam0 A lam =
        (τ : ℂ) ^ m * (lam - (lam0 : ℂ)) ^ (n + m) *
          (α * kummerNat m (n + m) z + β * kummerNat m (n + m + 1) z)) ∧
    (∀ (W W' W'' G : ℂ → ℂ) (z : ℂ),
      W 0 = 0 → W z = 0 →
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ => W ((s : ℂ) * z)) (z * W' ((t : ℂ) * z)) t ∧
        HasDerivAt (fun s : ℝ => W' ((s : ℂ) * z)) (z * W'' ((t : ℂ) * z)) t ∧
        W'' ((t : ℂ) * z) + G ((t : ℂ) * z) * W ((t : ℂ) * z) = 0) →
      ContinuousOn (fun t : ℝ => W' ((t : ℂ) * z)) (Icc 0 1) →
      ContinuousOn (fun t : ℝ => W ((t : ℂ) * z)) (Icc 0 1) →
      ContinuousOn (fun t : ℝ => G ((t : ℂ) * z)) (Icc 0 1) →
      z.re * (∫ t in (0 : ℝ)..1, ‖W' ((t : ℂ) * z)‖ ^ 2) =
        ∫ t in (0 : ℝ)..1, ‖W ((t : ℂ) * z)‖ ^ 2 * (z * G ((t : ℂ) * z)).re ∧
      ((∀ t ∈ Ioo (0 : ℝ) 1, 0 ≤ (z * G ((t : ℂ) * z)).re) →
        (∃ t ∈ Ioo (0 : ℝ) 1, W' ((t : ℂ) * z) ≠ 0) →
        0 ≤ z.re)) ∧
    (∀ (g L τ : ℝ), 0 < g → 0 < L → 0 < τ → τ < Real.sqrt (2 * L / g) →
      let lam0 : ℝ := (-2 + Real.sqrt (-(g * τ ^ 2 / L) + 2)) / τ
      let μ : ℝ := τ * lam0
      let kd : ℝ := 2 * (μ + 1) * Real.exp μ / τ
      let kp : ℝ := 2 * (5 * L * μ + g * τ ^ 2 + 3 * L) * Real.exp μ / (τ ^ 2 * L)
      let Δ : ℂ → ℂ := fun lam =>
        lam ^ 2 + ((g / L : ℝ) : ℂ) + ((kd : ℂ) * lam + (kp : ℂ)) * Complex.exp (-(τ : ℂ) * lam)
      (-1 ≤ lam0 * τ) →
      (-1 ≤ μ ∧ μ < -2 + Real.sqrt 2 ∧ lam0 < 0) ∧
      (∀ z : ℂ,
        (τ : ℂ) ^ 2 * Δ ((lam0 : ℂ) + z / (τ : ℂ)) = pendNorm μ z ∧
        pendNorm μ z =
          z ^ 3 * ∫ t in (0 : ℝ)..1,
            (((-1 - 2 * μ) * t ^ 2 + 2 * μ * t + 1 : ℝ) : ℂ) * Complex.exp (-z * (t : ℂ))) ∧
      (∀ k < 3, iteratedDeriv k Δ (lam0 : ℂ) = 0) ∧
      iteratedDeriv 3 Δ (lam0 : ℂ) = ((2 * (2 + μ) * τ : ℝ) : ℂ) ∧
      iteratedDeriv 3 Δ (lam0 : ℂ) ≠ 0 ∧
      (∀ μ' ∈ Icc (-1 : ℝ) 0, ∀ x om : ℝ, 0 ≤ x →
        (pendNorm μ' ⟨x, om⟩ = 0 → 0 ≤ pendH μ' x (om ^ 2)) ∧
        (3 ≤ |om| → pendH μ' x (om ^ 2) < 0)) ∧
      (∀ lam : ℂ, Δ lam = 0 → lam ≠ (lam0 : ℂ) → lam.re < lam0)) ∧
    (∀ (g L : ℝ), 0 < g → 0 < L →
      let τ : ℝ := Real.sqrt (2 * L / g)
      let lam0 : ℝ := -Real.sqrt (2 * g / L)
      let kd : ℝ := -Real.exp (-2) * Real.sqrt (2 * g / L)
      let kp : ℝ := -5 * Real.exp (-2) * g / L
      let Δ : ℂ → ℂ := fun lam =>
        lam ^ 2 + ((g / L : ℝ) : ℂ) + ((kd : ℂ) * lam + (kp : ℂ)) * Complex.exp (-(τ : ℂ) * lam)
      (∀ k < 4, iteratedDeriv k Δ (lam0 : ℂ) = 0) ∧
      iteratedDeriv 4 Δ (lam0 : ℂ) = ((4 * L / g : ℝ) : ℂ) ∧
      iteratedDeriv 4 Δ (lam0 : ℂ) ≠ 0) := by
  refine ⟨integral_poly_exp, ?_, delta_kummer_eq, hille_identity, ?_, ?_⟩
  -- (3) Theorem thm:max-mult
  · intro n m hn hm τ lam0 hτ P₀ Pτ hP₀m hP₀d hPτd
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro hzero
      let scale : ℝ := (-1 : ℝ) ^ n * τ ^ (m - n : ℤ) *
        ((n - 1).factorial : ℝ) / ((m - 1).factorial : ℝ) * Real.exp (τ * lam0)
      have hscale_ne : scale ≠ 0 := by
        dsimp only [scale]
        have h1 : (-1 : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by norm_num)
        have h2 : τ ^ (m - n : ℤ) ≠ 0 := zpow_ne_zero _ hτ.ne'
        have h3 : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
        have h4 : ((m - 1).factorial : ℝ) ≠ 0 := by positivity
        have h5 : Real.exp (τ * lam0) ≠ 0 := (Real.exp_pos _).ne'
        positivity
      let A : ℝ := 1 - Pτ.coeff m / scale
      obtain ⟨P0A, PtauA, hP0Am, hP0Ad, hPtauAd, hPtauAcm, hmatchA⟩ :=
        integralDelta_as_quasipoly hn hm τ lam0 A hτ
      have hcm_eq : PtauA.coeff m = Pτ.coeff m := by
        rw [hPtauAcm]
        have : 1 - A = Pτ.coeff m / scale := by dsimp only [A]; ring
        rw [this]
        dsimp only [scale]
        have hne_s : (-1 : ℝ) ^ n * τ ^ (m - n : ℤ) *
            ((n - 1).factorial : ℝ) / ((m - 1).factorial : ℝ) * Real.exp (τ * lam0) ≠ 0 := hscale_ne
        field_simp [hne_s]
      let D0 : Polynomial ℝ := (P₀ - P0A).comp (X + C lam0)
      let Dtau : Polynomial ℝ := C (Real.exp (-τ * lam0)) * (Pτ - PtauA).comp (X + C lam0)
      have hD0_deg : ∀ k, n ≤ k → D0.coeff k = 0 := by
        intro k hk
        have hsub : ∀ j, n ≤ j → (P₀ - P0A).coeff j = 0 := by
          intro j hj
          by_cases hje : j = n
          · subst hje
            rw [Polynomial.coeff_sub,
              show P₀.coeff j = 1 by rw [show j = P₀.natDegree from hP₀d.symm]; exact hP₀m.leadingCoeff,
              show P0A.coeff j = 1 by rw [show j = P0A.natDegree from hP0Ad.symm]; exact hP0Am.leadingCoeff,
              sub_self]
          · rw [Polynomial.coeff_sub,
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
              Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), sub_self]
        by_cases hne : P₀ - P0A = 0
        · simp only [D0, hne, Polynomial.zero_comp, Polynomial.coeff_zero]
        · have hlt : (P₀ - P0A).natDegree < n := by
            by_contra hge; push Not at hge
            exact Polynomial.leadingCoeff_ne_zero.mpr hne (hsub _ hge)
          have hcd : D0.natDegree < n := by
            calc D0.natDegree ≤ (P₀ - P0A).natDegree * (X + C lam0).natDegree :=
                Polynomial.natDegree_comp_le
              _ ≤ (P₀ - P0A).natDegree * 1 := Nat.mul_le_mul_left _ (by
                  calc (X + C lam0).natDegree ≤ max X.natDegree (C lam0).natDegree :=
                      Polynomial.natDegree_add_le _ _
                    _ ≤ max 1 0 := max_le_max (by simp) (by simp)
                    _ = 1 := by norm_num)
              _ < n := by omega
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hcd hk)
      have hDtau_deg : ∀ k, m ≤ k → Dtau.coeff k = 0 := by
        intro k hk
        have hsub : ∀ j, m ≤ j → (Pτ - PtauA).coeff j = 0 := by
          intro j hj
          by_cases hje : j = m
          · subst hje; rw [Polynomial.coeff_sub, hcm_eq, sub_self]
          · rw [Polynomial.coeff_sub, hPτd j (by omega), hPtauAd j (by omega), sub_self]
        by_cases hne : Pτ - PtauA = 0
        · simp [Dtau, hne]
        · have hlt : (Pτ - PtauA).natDegree < m := by
            by_contra hge; push Not at hge
            exact Polynomial.leadingCoeff_ne_zero.mpr hne (hsub _ hge)
          have hcd : ((Pτ - PtauA).comp (X + C lam0)).natDegree < m := by
            calc ((Pτ - PtauA).comp (X + C lam0)).natDegree
                ≤ (Pτ - PtauA).natDegree * (X + C lam0).natDegree := Polynomial.natDegree_comp_le
              _ ≤ (Pτ - PtauA).natDegree * 1 := Nat.mul_le_mul_left _ (by
                  calc (X + C lam0).natDegree ≤ max X.natDegree (C lam0).natDegree :=
                      Polynomial.natDegree_add_le _ _
                    _ ≤ max 1 0 := max_le_max (by simp) (by simp)
                    _ = 1 := by norm_num)
              _ < m := by omega
          dsimp only [Dtau]; rw [Polynomial.coeff_C_mul,
            Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hcd hk), mul_zero]
      have hD_eq : quasiPoly D0 Dtau τ = fun w =>
          quasiPoly P₀ Pτ τ (w + (lam0 : ℂ)) - integralDelta n m τ lam0 A (w + (lam0 : ℂ)) := by
        ext w
        rw [hmatchA]
        dsimp only [quasiPoly, D0, Dtau]
        have hc0 : evalC ((P₀ - P0A).comp (X + C lam0)) w =
            evalC P₀ (w + (lam0 : ℂ)) - evalC P0A (w + (lam0 : ℂ)) := by
          simp [evalC, Polynomial.eval₂_comp]
        have hc1 : evalC (C (Real.exp (-τ * lam0)) * (Pτ - PtauA).comp (X + C lam0)) w =
            Complex.exp (-(τ : ℂ) * (lam0 : ℂ)) *
              (evalC Pτ (w + (lam0 : ℂ)) - evalC PtauA (w + (lam0 : ℂ))) := by
          simp [evalC, Polynomial.eval₂_comp, Complex.ofReal_exp]
        rw [hc0, hc1]
        have hexp : Complex.exp (-(τ : ℂ) * (w + (lam0 : ℂ))) =
            Complex.exp (-(τ : ℂ) * w) * Complex.exp (-(τ : ℂ) * (lam0 : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [hexp]; ring
      have hD_zero : ∀ k < n + m, iteratedDeriv k (quasiPoly D0 Dtau τ) 0 = 0 := by
        intro k hk
        rw [hD_eq]
        have h1 : ContDiff ℂ ∞ (fun w : ℂ => quasiPoly P₀ Pτ τ (w + (lam0 : ℂ))) :=
          ((contDiff_evalC P₀).add ((Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul
            (contDiff_evalC Pτ))).comp (contDiff_id.add contDiff_const)
        have h2 : ContDiff ℂ ∞ (fun w : ℂ => integralDelta n m τ lam0 A (w + (lam0 : ℂ))) := by
          have : integralDelta n m τ lam0 A = quasiPoly P0A PtauA τ := funext hmatchA
          rw [this]
          exact ((contDiff_evalC P0A).add ((Complex.contDiff_exp.comp (contDiff_const.mul contDiff_id)).mul
            (contDiff_evalC PtauA))).comp (contDiff_id.add contDiff_const)
        rw [iteratedDeriv_fun_sub (h1.contDiffAt.of_le (nat_le_infty k)) (h2.contDiffAt.of_le (nat_le_infty k)),
          iteratedDeriv_comp_add_const', iteratedDeriv_comp_add_const', zero_add,
          hzero k hk, (integralDelta_derivs hn hm τ lam0 A).1 k hk, sub_self]
      obtain ⟨hD0z, hDtauz⟩ := quasipoly_unique hτ hD0_deg hDtau_deg hD_zero
      refine ⟨A, fun lam => ?_⟩
      have h := congrFun hD_eq (lam - (lam0 : ℂ))
      rw [hD0z, hDtauz] at h
      have hz0 : quasiPoly 0 0 τ (lam - (lam0 : ℂ)) = 0 := by simp [quasiPoly, evalC_zero]
      rw [hz0, sub_add_cancel] at h
      exact eq_of_sub_eq_zero h.symm
    · rintro ⟨A, hA⟩ k hk
      rw [show quasiPoly P₀ Pτ τ = integralDelta n m τ lam0 A from funext hA]
      exact (integralDelta_derivs hn hm τ lam0 A).1 k hk
    · intro A
      have hd := (integralDelta_derivs hn hm τ lam0 A).2
      refine ⟨hd, ?_⟩
      rw [hd]
      have hpre : (τ : ℂ) ^ m * ((n - 1).factorial : ℂ) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hτ.ne'))
          (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      rw [mul_eq_zero, or_iff_right hpre]
      have hm_ne : (m : ℝ) ≠ 0 := by positivity
      constructor
      · intro h
        have hr : ((n + m : ℕ) : ℝ) - A * (m : ℝ) = 0 := by exact_mod_cast h
        field_simp [hm_ne]; linarith
      · intro h; rw [h]; push_cast
        have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp [hmc]; ring
  -- (6) Proposition m3: delayed-PD pendulum
  · intro g L τ hg hL hτ hτ_lt lam0 μ kd kp Δ hμ_ge
    have hdisc_pos : 0 < -(g * τ ^ 2 / L) + 2 := by
      have h1 : τ ^ 2 < 2 * L / g := by
        have := pow_lt_pow_left₀ hτ_lt hτ.le (by norm_num : 2 ≠ 0)
        rwa [Real.sq_sqrt (by positivity)] at this
      have h2 : g * τ ^ 2 / L < 2 := by
        rw [div_lt_iff₀ hL]
        have := (lt_div_iff₀ hg).mp h1
        linarith
      linarith
    have hμ_eq : μ = -2 + Real.sqrt (-(g * τ ^ 2 / L) + 2) := by
      dsimp only [μ, lam0]; field_simp [hτ.ne']
    have hμ_lo : -1 ≤ μ := by dsimp only [μ]; linarith
    have hμ_hi : μ < -2 + Real.sqrt 2 := by
      rw [hμ_eq]
      have hsub : -(g * τ ^ 2 / L) + 2 < 2 := by
        have : 0 < g * τ ^ 2 / L := by positivity
        linarith
      linarith [Real.sqrt_lt_sqrt hdisc_pos.le hsub]
    have hμ_neg : μ < 0 := by
      have hsq2 : Real.sqrt 2 < 2 := by
        have := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) < 4)
        rwa [show Real.sqrt 4 = 2 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at this
      linarith
    have hlam0_neg : lam0 < 0 := by
      have : τ * lam0 < 0 := hμ_neg
      nlinarith
    have hg_eq : g * τ ^ 2 / L = 2 - (μ + 2) ^ 2 := by
      have : (μ + 2) ^ 2 = -(g * τ ^ 2 / L) + 2 := by
        rw [hμ_eq]; ring_nf
        exact Real.sq_sqrt (by
          rw [show 2 - g * τ ^ 2 * L⁻¹ = -(g * τ ^ 2 / L) + 2 by ring]
          exact hdisc_pos.le)
      linarith
    have hnorm : ∀ z : ℂ, (τ : ℂ) ^ 2 * Δ ((lam0 : ℂ) + z / (τ : ℂ)) = pendNorm μ z := by
      intro z
      dsimp only [Δ, pendNorm]
      have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
      have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
      have hexp : Complex.exp (-(τ : ℂ) * ((lam0 : ℂ) + z / (τ : ℂ))) =
          Complex.exp (-(μ : ℂ)) * Complex.exp (-z) := by
        rw [← Complex.exp_add]; congr 1
        dsimp only [μ]; push_cast; field_simp [hτc]; ring
      have he_cancel : Complex.exp (μ : ℂ) * Complex.exp (-(μ : ℂ)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      have hgl : ((g / L : ℝ) : ℂ) * (τ : ℂ) ^ 2 = ((2 - (μ + 2) ^ 2 : ℝ) : ℂ) := by
        have : (g / L) * τ ^ 2 = 2 - (μ + 2) ^ 2 := by rw [← hg_eq]; ring
        exact_mod_cast this
      have hkd_c : (kd : ℂ) = 2 * ((μ : ℂ) + 1) * Complex.exp (μ : ℂ) / (τ : ℂ) := by
        dsimp only [kd]; push_cast; rfl
      have hkp_c : (kp : ℂ) =
          2 * (5 * (L : ℂ) * (μ : ℂ) + (g : ℂ) * (τ : ℂ) ^ 2 + 3 * (L : ℂ)) *
            Complex.exp (μ : ℂ) / ((τ : ℂ) ^ 2 * (L : ℂ)) := by
        dsimp only [kp]; push_cast; rfl
      have hgt : (g : ℂ) * (τ : ℂ) ^ 2 = (L : ℂ) * (2 - ((μ : ℂ) + 2) ^ 2) := by
        have : g * τ ^ 2 = L * (2 - (μ + 2) ^ 2) := by
          have := (div_eq_iff hL.ne').mp hg_eq; linarith
        exact_mod_cast this
      have hlam_m : (τ : ℂ) * (lam0 : ℂ) = (μ : ℂ) := by dsimp only [μ]; push_cast; ring
      have hgl' : (τ : ℂ) ^ 2 * ((g / L : ℝ) : ℂ) = 2 - ((μ : ℂ) + 2) ^ 2 := by
        rw [mul_comm, hgl]; push_cast; rfl
      rw [hexp, hkd_c, hkp_c, hgt]
      field_simp [hτc, hLc]
      rw [hlam_m, hgl']
      linear_combination
        (2 * ((μ : ℂ) + 1) * ((μ : ℂ) + z) + 2 * (5 * (μ : ℂ) + (2 - ((μ : ℂ) + 2) ^ 2) + 3)) *
          Complex.exp (-z) * he_cancel
    let qμ : ℝ → ℝ := fun t => (-1 - 2 * μ) * t ^ 2 + 2 * μ * t + 1
    have hqμ_cd : ContinuousOn qμ (Icc 0 1) := by fun_prop
    have hG_cd : ContDiff ℂ ∞ (fun z : ℂ => ∫ t in (0 : ℝ)..1,
        (qμ t : ℂ) * Complex.exp (-z * (t : ℂ))) := by
      have h := contDiff_integral_exp qμ hqμ_cd (-1 : ℂ)
      have heq : (fun z : ℂ => ∫ t in (0 : ℝ)..1, (qμ t : ℂ) * Complex.exp (-z * (t : ℂ))) =
          fun z => ∫ t in (0 : ℝ)..1, (qμ t : ℂ) * Complex.exp ((-1 : ℂ) * (t : ℂ) * z) := by
        ext z; congr 1; ext t; congr 2; ring
      rwa [heq]
    have hΔ_eq : ∀ lam : ℂ, Δ lam = ((τ : ℂ) ^ 2)⁻¹ *
        ((τ : ℂ) * (lam - (lam0 : ℂ))) ^ 3 *
          ∫ t in (0 : ℝ)..1,
            (qμ t : ℂ) * Complex.exp (-((τ : ℂ) * (lam - (lam0 : ℂ))) * (t : ℂ)) := by
      intro lam
      have h := hnorm ((τ : ℂ) * (lam - (lam0 : ℂ)))
      have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
      have harg : (lam0 : ℂ) + (τ : ℂ) * (lam - (lam0 : ℂ)) / (τ : ℂ) = lam := by
        field_simp [hτc]; ring
      rw [harg, pendNorm_integral] at h
      calc Δ lam = ((τ : ℂ) ^ 2)⁻¹ * ((τ : ℂ) ^ 2 * Δ lam) := by field_simp [hτc]
        _ = ((τ : ℂ) ^ 2)⁻¹ * ((τ : ℂ) * (lam - (lam0 : ℂ))) ^ 3 * _ := by rw [h]; ring
    have hΔ_eq' : Δ = fun lam => (lam - (lam0 : ℂ)) ^ 3 *
        ((τ : ℂ) * ∫ t in (0 : ℝ)..1,
          (qμ t : ℂ) * Complex.exp (-(τ : ℂ) * (t : ℂ) * (lam - (lam0 : ℂ)))) := by
      ext lam
      rw [hΔ_eq lam]
      have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
      have : (fun t : ℝ => (qμ t : ℂ) *
          Complex.exp (-((τ : ℂ) * (lam - (lam0 : ℂ))) * (t : ℂ))) =
          fun t => (qμ t : ℂ) * Complex.exp (-(τ : ℂ) * (t : ℂ) * (lam - (lam0 : ℂ))) := by
        ext t; congr 2; ring
      rw [this]; field_simp [hτc]
    have hG_lam_cd : ContDiff ℂ ∞ (fun lam : ℂ => (τ : ℂ) *
        ∫ t in (0 : ℝ)..1, (qμ t : ℂ) * Complex.exp (-(τ : ℂ) * (t : ℂ) * (lam - (lam0 : ℂ)))) :=
      contDiff_const.mul ((contDiff_integral_exp qμ hqμ_cd (-(τ : ℂ))).comp
        (contDiff_id.sub contDiff_const))
    have hΔ3 : iteratedDeriv 3 Δ (lam0 : ℂ) = ((2 * (2 + μ) * τ : ℝ) : ℂ) := by
      rw [hΔ_eq', iteratedDeriv_pow_mul_eq hG_lam_cd]
      have hint : ∫ t in (0 : ℝ)..1, qμ t = (2 + μ) / 3 := by
        let F : ℝ → ℝ := fun t => (-1 - 2 * μ) * t ^ 3 / 3 + μ * t ^ 2 + t
        have hd : ∀ t : ℝ, HasDerivAt F (qμ t) t := by
          intro t
          have h1 := ((hasDerivAt_pow 3 t).const_mul (-1 - 2 * μ)).div_const 3
          have h2 := (hasDerivAt_pow 2 t).const_mul μ
          exact ((h1.add h2).add (hasDerivAt_id t)).congr_deriv (by dsimp only [qμ]; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
          ((by fun_prop : Continuous qμ).intervalIntegrable (μ := volume) 0 1)]
        dsimp only [F]; norm_num; ring
      simp only [sub_self, mul_zero, Complex.exp_zero, mul_one, intervalIntegral.integral_ofReal, hint]
      push_cast; norm_num; ring
    have hΔ3_ne : iteratedDeriv 3 Δ (lam0 : ℂ) ≠ 0 := by
      rw [hΔ3]
      exact Complex.ofReal_ne_zero.mpr (by nlinarith)
    have hfreq : ∀ μ' ∈ Icc (-1 : ℝ) 0, ∀ x om : ℝ, 0 ≤ x →
        (pendNorm μ' ⟨x, om⟩ = 0 → 0 ≤ pendH μ' x (om ^ 2)) ∧
        (3 ≤ |om| → pendH μ' x (om ^ 2) < 0) := by
      intro μ' hμ' x om hx
      refine ⟨?_, fun hom => pendH_neg_of_three_le hμ' hx hom⟩
      intro hroot
      let z : ℂ := ⟨x, om⟩
      let P0z : ℂ := z ^ 2 + 2 * (μ' : ℂ) * z - (4 * (μ' : ℂ) + 2)
      let Ptz : ℂ := (2 * (μ' : ℂ) + 2) * z + (4 * (μ' : ℂ) + 2)
      have heq_p : Ptz * Complex.exp (-z) = -P0z := by
        dsimp only [pendNorm] at hroot; linear_combination hroot
      have hnorm_sq : ‖Ptz‖ ^ 2 = ‖P0z‖ ^ 2 * Real.exp (2 * x) := by
        have h1 : ‖Ptz‖ * Real.exp (-x) = ‖P0z‖ := by
          have := congrArg norm heq_p
          simpa [norm_mul, Complex.norm_exp, z] using this
        have h2 : ‖Ptz‖ = ‖P0z‖ * Real.exp x := by
          calc ‖Ptz‖ = (‖Ptz‖ * Real.exp (-x)) * Real.exp x := by
                rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
            _ = ‖P0z‖ * Real.exp x := by rw [h1]
        have h3 := congrArg (· ^ 2) h2
        rw [mul_pow, ← Real.exp_nat_mul] at h3
        simpa [mul_comm] using h3
      have hbound : ‖P0z‖ ^ 2 * (1 + 2 * x) ≤ ‖Ptz‖ ^ 2 := by
        rw [hnorm_sq]
        exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (2 * x)]) (sq_nonneg _)
      have hH_eq : pendH μ' x (om ^ 2) = ‖Ptz‖ ^ 2 - ‖P0z‖ ^ 2 * (1 + 2 * x) := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
          Complex.normSq_apply, Complex.normSq_apply]
        dsimp only [P0z, Ptz, z, pendH]
        simp [sq, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
          Complex.mul_re, Complex.mul_im]
        ring
      linarith
    have hdom : ∀ lam : ℂ, Δ lam = 0 → lam ≠ (lam0 : ℂ) → lam.re < lam0 := by
      intro lam hroot hne
      by_contra hge; push Not at hge
      let z : ℂ := (τ : ℂ) * (lam - (lam0 : ℂ))
      have hz_ne : z ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hτ.ne') (sub_ne_zero.mpr hne)
      have hzx : 0 ≤ z.re := by
        dsimp only [z]; simp [Complex.mul_re]; exact mul_nonneg hτ.le (by linarith)
      have hz_root : pendNorm μ z = 0 := by
        have h := hnorm z
        have harg : (lam0 : ℂ) + z / (τ : ℂ) = lam := by
          dsimp only [z]; have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
          field_simp [hτc]; ring
        rw [harg, hroot, mul_zero] at h; exact h.symm
      have hω_lt : |z.im| < 3 := by
        by_contra hge3; push Not at hge3
        have hp := hfreq μ ⟨hμ_lo, hμ_neg.le⟩ z.re z.im hzx
        have h1 : 0 ≤ pendH μ z.re (z.im ^ 2) := hp.1 (by simpa using hz_root)
        have h2 : pendH μ z.re (z.im ^ 2) < 0 := hp.2 hge3
        linarith
      have hInt_zero : ∫ t in (0 : ℝ)..1, (qμ t : ℂ) * Complex.exp (-z * (t : ℂ)) = 0 := by
        rw [pendNorm_integral] at hz_root
        exact (mul_eq_zero.mp hz_root).resolve_left (pow_ne_zero 3 hz_ne)
      have hq_pos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < qμ t := by
        intro t ht
        have hfac : qμ t = (1 - t) * (1 + (1 + 2 * μ) * t) := by dsimp only [qμ]; ring
        rw [hfac]
        apply mul_pos (by linarith [ht.2])
        nlinarith [ht.1, ht.2, hμ_lo]
      by_cases hω0 : z.im = 0
      · have hx_pos : 0 < z.re := by
          apply lt_of_le_of_ne hzx
          intro h0; exact hz_ne (Complex.ext h0.symm hω0)
        have hre : ∫ t in (0 : ℝ)..1, qμ t * Real.exp (-z.re * t) = 0 := by
          have := congrArg Complex.re hInt_zero
          rw [← Complex.reCLM_apply,
            ← ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM
              ((by fun_prop : Continuous fun t : ℝ => (qμ t : ℂ) * Complex.exp (-z * (t : ℂ))).intervalIntegrable
                (μ := volume) 0 1)] at this
          have hrew : (fun t : ℝ => Complex.reCLM ((qμ t : ℂ) * Complex.exp (-z * (t : ℂ)))) =
              fun t => qμ t * Real.exp (-z.re * t) := by
            ext t; simp [Complex.mul_re, Complex.exp_re, hω0]
          rw [hrew] at this; simpa using this
        have hpos : 0 < ∫ t in (0 : ℝ)..1, qμ t * Real.exp (-z.re * t) :=
          intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1) (by fun_prop)
            (fun t ht => mul_nonneg (by
              have : qμ t = (1 - t) * (1 + (1 + 2 * μ) * t) := by dsimp only [qμ]; ring
              rw [this]; exact mul_nonneg (by linarith [ht.2]) (by nlinarith [ht.1.le, ht.2, hμ_lo]))
              (Real.exp_pos _).le)
            ⟨1 / 2, by norm_num, mul_pos (hq_pos (1 / 2) (by norm_num)) (Real.exp_pos _)⟩
        linarith
      · have him : ∫ t in (0 : ℝ)..1, qμ t * Real.exp (-z.re * t) * Real.sin (|z.im| * t) = 0 := by
          have := congrArg Complex.im hInt_zero
          rw [← Complex.imCLM_apply,
            ← ContinuousLinearMap.intervalIntegral_comp_comm Complex.imCLM
              ((by fun_prop : Continuous fun t : ℝ => (qμ t : ℂ) * Complex.exp (-z * (t : ℂ))).intervalIntegrable
                (μ := volume) 0 1)] at this
          have hrew : (fun t : ℝ => Complex.imCLM ((qμ t : ℂ) * Complex.exp (-z * (t : ℂ)))) =
              fun t => -(qμ t * Real.exp (-z.re * t) * Real.sin (z.im * t)) := by
            ext t; simp [Complex.mul_im, Complex.exp_im, Complex.exp_re, Real.sin_neg]; ring
          rw [hrew, intervalIntegral.integral_neg, Complex.zero_im] at this
          have h0 : ∫ t in (0 : ℝ)..1, qμ t * Real.exp (-z.re * t) * Real.sin (z.im * t) = 0 := by
            linarith
          rcases lt_or_gt_of_ne hω0 with hlt | hgt
          · rw [abs_of_neg hlt]
            have : (fun t : ℝ => qμ t * Real.exp (-z.re * t) * Real.sin (-z.im * t)) =
                fun t => -(qμ t * Real.exp (-z.re * t) * Real.sin (z.im * t)) := by
              ext t; rw [show -z.im * t = -(z.im * t) by ring, Real.sin_neg]; ring
            rw [this, intervalIntegral.integral_neg, h0, neg_zero]
          · rw [abs_of_pos hgt]; exact h0
        have hsin_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ Real.sin (|z.im| * t) := by
          intro t ht
          apply Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (abs_nonneg _) ht.1)
          have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
          nlinarith [ht.1, ht.2, hω_lt, abs_nonneg z.im]
        have hsin_pos : 0 < Real.sin (|z.im| * (1 / 2)) := by
          apply Real.sin_pos_of_pos_of_lt_pi
          · exact mul_pos (abs_pos.mpr hω0) (by norm_num)
          · have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
            nlinarith [hω_lt]
        have hpos : 0 < ∫ t in (0 : ℝ)..1, qμ t * Real.exp (-z.re * t) * Real.sin (|z.im| * t) :=
          intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1) (by fun_prop)
            (fun t ht => mul_nonneg (mul_nonneg (by
              have : qμ t = (1 - t) * (1 + (1 + 2 * μ) * t) := by dsimp only [qμ]; ring
              rw [this]; exact mul_nonneg (by linarith [ht.2]) (by nlinarith [ht.1.le, ht.2, hμ_lo]))
              (Real.exp_pos _).le)
              (hsin_nn t (Ioc_subset_Icc_self ht)))
            ⟨1 / 2, by norm_num, mul_pos (mul_pos (hq_pos (1 / 2) (by norm_num)) (Real.exp_pos _)) hsin_pos⟩
        linarith
    exact ⟨⟨hμ_lo, hμ_hi, hlam0_neg⟩,
      fun z => ⟨hnorm z, pendNorm_integral μ z⟩,
      fun k hk => by rw [hΔ_eq']; exact iteratedDeriv_pow_mul_lt hk hG_lam_cd,
      hΔ3, hΔ3_ne, hfreq, hdom⟩
  -- (7) GMID quadruple root
  · intro g L hg hL τ lam0 kd kp Δ
    have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (by positivity)
    have hτ_sq : τ ^ 2 = 2 * L / g := Real.sq_sqrt (by positivity)
    have hlam0_τ : τ * lam0 = -2 := by
      dsimp only [τ, lam0]
      rw [mul_neg, ← Real.sqrt_mul (by positivity)]
      have : 2 * L / g * (2 * g / L) = 4 := by field_simp [hg.ne', hL.ne']; ring
      rw [this]; norm_num
    have hkd_τ : τ * kd = -2 * Real.exp (-2) := by
      dsimp only [τ, kd]
      rw [show Real.sqrt (2 * L / g) * (-Real.exp (-2) * Real.sqrt (2 * g / L)) =
        -Real.exp (-2) * (Real.sqrt (2 * L / g) * Real.sqrt (2 * g / L)) by ring,
        ← Real.sqrt_mul (by positivity)]
      have : 2 * L / g * (2 * g / L) = 4 := by field_simp [hg.ne', hL.ne']; ring
      rw [this]; norm_num; ring
    have hkp_τ : τ ^ 2 * kp = -10 * Real.exp (-2) := by
      dsimp only [kp]; rw [hτ_sq]; field_simp [hg.ne', hL.ne']; ring
    have hg_τ : τ ^ 2 * (g / L) = 2 := by rw [hτ_sq]; field_simp [hg.ne', hL.ne']
    let qg : ℝ → ℝ := fun t => 3 * t ^ 2 - 4 * t + 1
    have hqg_cd : ContinuousOn qg (Icc 0 1) := by fun_prop
    have hΔ_eq : Δ = fun lam => (lam - (lam0 : ℂ)) ^ 3 *
        ((τ : ℂ) * ∫ t in (0 : ℝ)..1,
          (qg t : ℂ) * Complex.exp (-(τ : ℂ) * (t : ℂ) * (lam - (lam0 : ℂ)))) := by
      ext lam
      set z : ℂ := (τ : ℂ) * (lam - (lam0 : ℂ))
      have hnorm_g : (τ : ℂ) ^ 2 * Δ lam = pendNorm (-2) z := by
        dsimp only [Δ, pendNorm]
        have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ_pos.ne'
        have hexp : Complex.exp (-(τ : ℂ) * lam) = Complex.exp (2 : ℂ) * Complex.exp (-z) := by
          rw [← Complex.exp_add]; congr 1
          have : (τ : ℂ) * (lam0 : ℂ) = -2 := by exact_mod_cast hlam0_τ
          dsimp only [z]; linear_combination -this
        have he_cancel : Complex.exp (-2 : ℂ) * Complex.exp (2 : ℂ) = 1 := by
          rw [← Complex.exp_add]; simp
        have h1 : (τ : ℂ) * (lam0 : ℂ) = -2 := by exact_mod_cast hlam0_τ
        have h2 : (τ : ℂ) * (kd : ℂ) = -2 * Complex.exp (-2 : ℂ) := by
          have := congrArg (Complex.ofReal : ℝ → ℂ) hkd_τ
          simpa using this
        have h3 : (τ : ℂ) ^ 2 * (kp : ℂ) = -10 * Complex.exp (-2 : ℂ) := by
          have := congrArg (Complex.ofReal : ℝ → ℂ) hkp_τ
          simpa using this
        have h4 : (τ : ℂ) ^ 2 * ((g / L : ℝ) : ℂ) = 2 := by exact_mod_cast hg_τ
        have hlam_rw : (τ : ℂ) * lam = z - 2 := by dsimp only [z]; linear_combination h1
        rw [hexp]
        have hstep1 : (τ : ℂ) ^ 2 * (lam ^ 2 + ((g / L : ℝ) : ℂ) +
            ((kd : ℂ) * lam + (kp : ℂ)) * (Complex.exp 2 * Complex.exp (-z))) =
            ((τ : ℂ) * lam) ^ 2 + (τ : ℂ) ^ 2 * ((g / L : ℝ) : ℂ) +
            (((τ : ℂ) * (kd : ℂ)) * ((τ : ℂ) * lam) + (τ : ℂ) ^ 2 * (kp : ℂ)) *
              (Complex.exp 2 * Complex.exp (-z)) := by ring
        rw [hstep1, h2, h3, h4, hlam_rw]
        push_cast
        linear_combination (-2 * (z - 2) - 10) * Complex.exp (-z) * he_cancel
      have hp := pendNorm_integral (-2) z
      have hqg_eq : (fun t : ℝ => (((-1 - 2 * (-2 : ℝ)) * t ^ 2 + 2 * (-2 : ℝ) * t + 1 : ℝ) : ℂ) *
          Complex.exp (-z * (t : ℂ))) =
          fun t => (qg t : ℂ) * Complex.exp (-(τ : ℂ) * (t : ℂ) * (lam - (lam0 : ℂ))) := by
        ext t; dsimp only [qg, z]; push_cast; ring_nf
      rw [hqg_eq] at hp
      rw [hp] at hnorm_g
      have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ_pos.ne'
      calc Δ lam = ((τ : ℂ) ^ 2)⁻¹ * ((τ : ℂ) ^ 2 * Δ lam) := by field_simp [hτc]
        _ = (lam - (lam0 : ℂ)) ^ 3 * ((τ : ℂ) * _) := by
            rw [hnorm_g]; dsimp only [z]; field_simp [hτc]
    let G : ℂ → ℂ := fun lam => (τ : ℂ) *
      ∫ t in (0 : ℝ)..1, (qg t : ℂ) * Complex.exp (-(τ : ℂ) * (t : ℂ) * (lam - (lam0 : ℂ)))
    have hG_cd : ContDiff ℂ ∞ G :=
      contDiff_const.mul ((contDiff_integral_exp qg hqg_cd (-(τ : ℂ))).comp
        (contDiff_id.sub contDiff_const))
    have hΔ3 : iteratedDeriv 3 Δ (lam0 : ℂ) = 0 := by
      rw [hΔ_eq, iteratedDeriv_pow_mul_eq hG_cd]
      have hint : ∫ t in (0 : ℝ)..1, qg t = 0 := by
        let F : ℝ → ℝ := fun t => t ^ 3 - 2 * t ^ 2 + t
        have hd : ∀ t : ℝ, HasDerivAt F (qg t) t := fun t => by
          exact (((hasDerivAt_pow 3 t).sub ((hasDerivAt_pow 2 t).const_mul 2)).add
            (hasDerivAt_id t)).congr_deriv (by dsimp only [qg]; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
          ((by fun_prop : Continuous qg).intervalIntegrable (μ := volume) 0 1)]
        dsimp only [F]; norm_num
      simp [G, intervalIntegral.integral_ofReal, hint]
    have hΔ4 : iteratedDeriv 4 Δ (lam0 : ℂ) = ((4 * L / g : ℝ) : ℂ) := by
      rw [hΔ_eq, show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_pow_mul_succ hG_cd]
      have hdG : deriv G (lam0 : ℂ) =
          (τ : ℂ) * ((-(τ : ℂ)) * ∫ t in (0 : ℝ)..1, ((qg t * t : ℝ) : ℂ)) := by
        let h : ℂ → ℂ := fun w => ∫ t in (0 : ℝ)..1, (qg t : ℂ) * Complex.exp (-(τ : ℂ) * (t : ℂ) * w)
        have hd_shift : deriv (fun lam : ℂ => h (lam - (lam0 : ℂ))) (lam0 : ℂ) = deriv h 0 := by
          have h1 := iteratedDeriv_comp_add_const' 1 h (-(lam0 : ℂ)) (lam0 : ℂ)
          simpa only [iteratedDeriv_one, add_neg_cancel, ← sub_eq_add_neg] using h1
        have hG_deriv : deriv G (lam0 : ℂ) = (τ : ℂ) * deriv h 0 := by
          dsimp only [G]
          rw [deriv_const_mul_field, hd_shift]
        rw [hG_deriv, (hasDerivAt_integral_exp qg hqg_cd (-(τ : ℂ)) 0).deriv]
        simp only [mul_zero, Complex.exp_zero, mul_one]
        rw [← intervalIntegral.integral_const_mul, ← mul_assoc,
          ← intervalIntegral.integral_const_mul]
        apply intervalIntegral.integral_congr; intro t _; ring
      have hint : ∫ t in (0 : ℝ)..1, qg t * t = -(1 / 12 : ℝ) := by
        let F : ℝ → ℝ := fun t => 3 * t ^ 4 / 4 - 4 * t ^ 3 / 3 + t ^ 2 / 2
        have hd : ∀ t : ℝ, HasDerivAt F (qg t * t) t := fun t => by
          have h1 := ((hasDerivAt_pow 4 t).const_mul 3).div_const 4
          have h2 := ((hasDerivAt_pow 3 t).const_mul 4).div_const 3
          have h3 := (hasDerivAt_pow 2 t).div_const 2
          exact ((h1.sub h2).add h3).congr_deriv (by dsimp only [qg]; ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
          ((by fun_prop : Continuous fun t : ℝ => qg t * t).intervalIntegrable (μ := volume) 0 1)]
        dsimp only [F]; norm_num
      rw [hdG, intervalIntegral.integral_ofReal, hint]
      have hreal : (24 : ℝ) * (τ * (-τ * -(1 / 12))) = 4 * L / g := by
        have : 24 * (τ * (-τ * -(1 / 12))) = 2 * τ ^ 2 := by ring
        rw [this, hτ_sq]; ring
      simpa [Nat.factorial] using (congrArg (Complex.ofReal : ℝ → ℂ) hreal)
    refine ⟨fun k hk => ?_, hΔ4, ?_⟩
    · interval_cases k
      · rw [hΔ_eq]; exact iteratedDeriv_pow_mul_lt (by norm_num) hG_cd
      · rw [hΔ_eq]; exact iteratedDeriv_pow_mul_lt (by norm_num) hG_cd
      · rw [hΔ_eq]; exact iteratedDeriv_pow_mul_lt (by norm_num) hG_cd
      · exact hΔ3
    · rw [hΔ4]; exact Complex.ofReal_ne_zero.mpr (by positivity)

end OMA.P_arxiv_2209_06757_c2

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_06757_c2.main :=
  ⟨OMA.P_arxiv_2209_06757_c2.parent_prop, OMA.P_arxiv_2209_06757_c2.main_body⟩
