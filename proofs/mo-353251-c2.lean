import OMAStatements.S_mo_353251_c2

open MeasureTheory Set Filter
open scoped Topology
open OMA.S_mo_353251_c2

namespace LeRoy353251

lemma moment_eq {x : ℝ} (hx : 0 ≤ x) : moment x = Real.Gamma (x + 2) := by
  rw [Real.Gamma_eq_integral (by linarith : 0 < x + 2), show x + 2 - 1 = x + 1 by ring]
  rfl

lemma gamma_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt Real.Gamma (logMoment x) (x + 2) := by
  have h : 0 < (↑(x + 2 : ℝ) : ℂ).re := by simp; linarith
  have d : HasDerivAt Complex.Gamma (↑(logMoment x) : ℂ) (↑(x + 2 : ℝ)) := by
    have H := Complex.hasDerivAt_GammaIntegral h
    have eq : (↑(logMoment x) : ℂ) = ∫ t : ℝ in Ioi 0,
        (t : ℂ) ^ (↑(x + 2 : ℝ) - 1 : ℂ) * (↑(Real.log t) * ↑(Real.exp (-t))) := by
      rw [logMoment, ← integral_complex_ofReal]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      simp only [Complex.ofReal_mul, Complex.ofReal_cpow (le_of_lt (mem_Ioi.mp ht))]
      rw [show (↑(x + 2 : ℝ) : ℂ) - 1 = ↑(x + 1 : ℝ) by push_cast; ring]
    rw [eq]
    apply H.congr_of_eventuallyEq
    filter_upwards [Complex.continuous_re.continuousAt.eventually (lt_mem_nhds h)] with s hs
    exact Complex.Gamma_eq_integral hs
  simpa only [Complex.ofReal_re] using! d.real_of_complex

lemma gamma_analytic {s : ℝ} (hs : 0 < s) : AnalyticAt ℝ Real.Gamma s := by
  have hd : DifferentiableOn ℂ Complex.Gamma {w | 0 < w.re} := by
    intro w hw
    apply DifferentiableAt.differentiableWithinAt
    apply Complex.differentiableAt_Gamma
    intro n e
    change 0 < w.re at hw
    rw [e] at hw
    simp at hw
    exact (Nat.cast_nonneg n).not_gt hw
  have hm : {w : ℂ | 0 < w.re} ∈ 𝓝 (s : ℂ) :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simpa)
  exact (hd.analyticAt hm).re_ofReal

private noncomputable def L (z : ℂ) : ℂ := Complex.log (-z)
private noncomputable def D (α x : ℝ) := α * (logMoment x / moment x)
private noncomputable def F (α : ℝ) (z : ℂ) (x : ℝ) :=
  Complex.exp (↑x * L z - ↑(α * Real.log (Real.Gamma (x + 2))))
private noncomputable def V (α : ℝ) (z : ℂ) (x : ℝ) :=
  F α z x * (L z - ↑(D α x))
private noncomputable def A (α : ℝ) (z : ℂ) (x : ℝ) :=
  Real.exp (x * (L z).re - α * Real.log (Real.Gamma (x + 2)))
private noncomputable def B (α : ℝ) (z : ℂ) (x : ℝ) :=
  A α z x * ((L z).re - D α x)

variable (α : ℝ) (z : ℂ)

private lemma log_deriv {x : ℝ} (hx : 0 ≤ x) :
    HasDerivAt (fun t => α * Real.log (Real.Gamma (t + 2))) (D α x) x := by
  have h := (gamma_deriv hx).log (Real.Gamma_pos_of_pos (by linarith : 0 < x + 2)).ne'
  have h' := h.comp x ((hasDerivAt_id' x).add_const 2)
  simpa only [Function.comp_def, mul_one, D, moment_eq hx] using h'.const_mul α

private lemma dF {x : ℝ} (hx : 0 ≤ x) : HasDerivAt (F α z) (V α z x) x := by
  have h := ((hasDerivAt_id' x).ofReal_comp.mul_const (L z)).sub
    (log_deriv α hx).ofReal_comp
  simpa only [Complex.ofReal_one, one_mul, F, V] using! h.cexp

private lemma dA {x : ℝ} (hx : 0 ≤ x) : HasDerivAt (A α z) (B α z x) x := by
  have h := ((hasDerivAt_id' x).mul_const (L z).re).sub (log_deriv α hx)
  simpa only [one_mul, A, B] using! h.exp

private lemma contD : ContinuousOn (D α) (Ici 0) := by
  have he : EqOn (D α) (fun x => α * (deriv Real.Gamma (x + 2) / Real.Gamma (x + 2))) (Ici 0) := by
    intro x hx
    simp only [D, moment_eq hx, (gamma_deriv hx).deriv]
  refine ContinuousOn.congr ?_ he
  intro x hx
  have hp : 0 < x + 2 := by have := mem_Ici.mp hx; linarith
  have h := gamma_analytic hp
  have hc : ContinuousAt (fun y => y + 2) x := by fun_prop
  exact (continuousAt_const.mul ((h.deriv.continuousAt.comp (f := fun y : ℝ => y + 2) hc).div
    (h.continuousAt.comp (f := fun y : ℝ => y + 2) hc) (Real.Gamma_pos_of_pos hp).ne')).continuousWithinAt

private lemma contV : ContinuousOn (V α z) (Ici 0) :=
  (show ContinuousOn (F α z) (Ici 0) from
    fun _ hx => (dF α z hx).continuousAt.continuousWithinAt).mul
      (continuousOn_const.sub (Complex.continuous_ofReal.comp_continuousOn (contD α)))

private lemma contB : ContinuousOn (B α z) (Ici 0) :=
  (show ContinuousOn (A α z) (Ici 0) from
    fun _ hx => (dA α z hx).continuousAt.continuousWithinAt).mul
      (continuousOn_const.sub (contD α))

/- 对 log Γ 使用长度为一的割线，控制振幅的对数导数。 -/
private lemma D_lower (ha : 1 < α) {x : ℝ} (hx : 0 ≤ x) :
    Real.log (x + 1) ≤ D α x := by
  have hp : 0 < x + 1 := by linarith
  have hq : 0 < x + 2 := by linarith
  have h := Real.convexOn_log_Gamma.slope_le_of_hasDerivAt
    hp hq (by linarith : x + 1 < x + 2) ((gamma_deriv hx).log (Real.Gamma_pos_of_pos hq).ne')
  rw [slope_def_field, show x + 2 - (x + 1) = 1 by ring, div_one,
    Function.comp_apply, Function.comp_apply] at h
  have e : Real.Gamma (x + 2) = (x + 1) * Real.Gamma (x + 1) := by
    rw [show x + 2 = (x + 1) + 1 by ring, Real.Gamma_add_one hp.ne']
  nth_rw 1 [e] at h
  rw [Real.log_mul hp.ne' (Real.Gamma_pos_of_pos hp).ne', add_sub_cancel_right] at h
  rw [D, moment_eq hx]
  exact h.trans (le_mul_of_one_le_left ((Real.log_nonneg (by linarith)).trans h) ha.le)

private lemma tail_bound {x : ℝ} (hx : 2 * ‖L z‖ ≤ D α x) :
    ‖V α z x‖ ≤ (-3 : ℝ) * B α z x := by
  have hp : 0 ≤ D α x := by linarith [norm_nonneg (L z)]
  have he : ‖F α z x‖ = A α z x := by
    simp [F, Complex.norm_exp, A]
  have ht := norm_sub_le (L z) (↑(D α x) : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg hp] at ht
  rw [V, norm_mul, he, B, mul_left_comm (-3 : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  linarith [(le_abs_self (L z).re).trans (Complex.abs_re_le_norm (L z))]

private lemma intV (ha : 1 < α) : IntegrableOn (V α z) (Ioi 0) := by
  let a := Real.exp (2 * ‖L z‖)
  have ha0 : 0 ≤ a := (Real.exp_pos _).le
  have sub : ∀ b, Icc a b ⊆ Ici 0 := fun _ _ hx => ha0.trans hx.1
  have ht : IntegrableOn (V α z) (Ioi a) := by
    refine integrableOn_Ioi_of_intervalIntegral_norm_bounded (3 * A α z a) a
      (fun b => ((contV α z).mono (sub b)).integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      tendsto_id ?_
    filter_upwards [eventually_ge_atTop a] with b hb
    have hV := ((contV α z).mono (sub b)).intervalIntegrable_of_Icc (μ := volume) hb
    have hB := ((contB α z).mono (sub b)).intervalIntegrable_of_Icc (μ := volume) hb
    have he : (∫ x in a..b, B α z x) = A α z b - A α z a := by
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt _ hB
      rw [uIcc_of_le hb]
      exact fun x hx => dA α z (sub b hx)
    calc
      _ ≤ ∫ x in a..b, (-3 : ℝ) * B α z x := by
        refine intervalIntegral.integral_mono_on hb hV.norm (hB.const_mul _) ?_
        intro x hx
        apply tail_bound
        have hl := Real.log_le_log (Real.exp_pos (2 * ‖L z‖))
          (show a ≤ x + 1 by linarith [hx.1])
        rw [Real.log_exp] at hl
        exact hl.trans (D_lower α ha (sub b hx))
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul, he]
        linarith [show 0 < A α z b from Real.exp_pos _]
  rw [← Ioc_union_Ioi_eq_Ioi ha0]
  exact (((contV α z).mono (show Icc 0 a ⊆ Ici 0 from fun _ h => h.1)).integrableOn_Icc.mono_set
    Ioc_subset_Icc_self).union ht

private noncomputable def wave (x : ℝ) : ℂ :=
  ↑(Real.sin (x * Real.pi) / |Real.sin (x * Real.pi)|)

private lemma kernel_eq {x : ℝ} (hx : 0 ≤ x) : kernel α z x = wave x * V α z x := by
  simp only [kernel, wave, V, F, L, D, moment_eq hx]

private lemma intKernel (ha : 1 < α) : IntegrableOn (kernel α z) (Ioi 0) := by
  have hv := (intV α z ha).integrable
  have hw : Measurable wave := by unfold wave; fun_prop
  have hi : Integrable (fun x => wave x * V α z x) (volume.restrict (Ioi 0)) := by
    refine hv.norm.mono' (hw.aestronglyMeasurable.mul hv.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [norm_mul]
    apply mul_le_of_le_one_left (norm_nonneg _)
    rw [wave, Complex.norm_real, Real.norm_eq_abs, abs_div, abs_abs]
    by_cases h : Real.sin (x * Real.pi) = 0
    · simp [h]
    · rw [div_self (abs_ne_zero.mpr h)]
  apply hi.congr
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
  exact (kernel_eq α z (mem_Ioi.mp hx).le).symm

private lemma wave_eq (n : ℕ) {x : ℝ} (hx : x ∈ Ioo (n : ℝ) (↑(n+1 : ℕ))) :
    wave x = (-1 : ℂ) ^ n := by
  have h0 := hx.1
  have h1 := hx.2
  push_cast at h1
  have hp : 0 < Real.sin ((x - n) * Real.pi) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · exact mul_pos (by linarith) Real.pi_pos
    · exact mul_lt_of_lt_one_left Real.pi_pos (by linarith)
  have he : Real.sin (x * Real.pi) = (-1) ^ n * Real.sin ((x - n) * Real.pi) := by
    rw [← Real.sin_add_nat_mul_pi, show (x - n) * Real.pi + n * Real.pi = x * Real.pi by ring]
  rw [wave, he, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos hp,
    mul_div_cancel_right₀ _ hp.ne']
  push_cast
  rfl

private lemma cell (n : ℕ) :
    (∫ x in (n : ℝ)..↑(n + 1 : ℕ), kernel α z x) =
      (-1 : ℂ) ^ n * (F α z ↑(n+1 : ℕ) - F α z n) := by
  have h : (n : ℝ) ≤ ↑(n+1 : ℕ) := by exact_mod_cast Nat.le_succ n
  have sub : Icc (n : ℝ) ↑(n+1 : ℕ) ⊆ Ici 0 := fun _ hx => (Nat.cast_nonneg n).trans hx.1
  have hd : ∀ x ∈ uIcc (n : ℝ) ↑(n+1 : ℕ), HasDerivAt (F α z) (V α z x) x := by
    rw [uIcc_of_le h]
    exact fun x hx => dF α z (sub hx)
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (((contV α z).mono sub).intervalIntegrable_of_Icc (μ := volume) h),
    ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr_Ioo_of_le h fun x hx => ?_
  rw [kernel_eq α z ((Nat.cast_nonneg n).trans hx.1.le), wave_eq n hx]

private noncomputable def term (k : ℕ) : ℂ :=
  z ^ k / (↑((k.factorial : ℝ) ^ α) : ℂ)

private lemma summable_term (ha : 1 < α) : Summable (term α z) := by
  refine Summable.of_norm_bounded (Real.summable_pow_div_factorial ‖z‖) fun k => ?_
  have hk : (1 : ℝ) ≤ k.factorial := by exact_mod_cast Nat.factorial_pos k
  rw [term, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (Real.self_le_rpow_of_one_le hk ha.le)

private lemma sample (n : ℕ) :
    z * ((-1 : ℂ) ^ n * F α z n) = term α z (n + 1) := by
  have hg : Real.Gamma ((n : ℝ) + 2) = (↑(n+1).factorial : ℝ) := by
    rw [← Real.Gamma_nat_eq_factorial]
    push_cast
    ring_nf
  have hp : (0 : ℝ) < (n + 1).factorial := by positivity
  rw [F, hg, Complex.exp_sub, ← Complex.ofReal_exp, mul_comm α, ← Real.rpow_def_of_pos hp,
    Complex.ofReal_natCast, Complex.exp_nat_mul, term, pow_succ]
  by_cases hz : z = 0
  · simp [hz]
  rw [L, Complex.exp_log (neg_ne_zero.mpr hz), ← mul_div_assoc, ← mul_pow, neg_mul_neg, one_mul]
  ring

private lemma cell_terms (n : ℕ) :
    z * (∫ x in (n : ℝ)..↑(n+1 : ℕ), kernel α z x) =
      -(term α z (n + 2) + term α z (n + 1)) := by
  rw [cell, ← sample α z (n+1), ← sample α z n, pow_succ]
  ring

lemma representation (ha : 1 < α) :
    IntegrableOn (kernel α z) (Ioi 0) ∧
    HasSum (term α z) (1 + z * (1 - ∫ x in Ioi (0 : ℝ), kernel α z x) / 2) := by
  have hi := intKernel α z ha
  refine ⟨hi, ?_⟩
  let S := ∑' k, term α z k
  have hs : HasSum (term α z) S := (summable_term α z ha).hasSum
  have h1 := (hasSum_nat_add_iff' 1).mpr hs
  have h2 := (hasSum_nat_add_iff' 2).mpr hs
  have ht := (h2.add h1).neg.tendsto_sum_nat
  have hu := (intervalIntegral_tendsto_integral_Ioi 0 hi
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul z
  have he : z * (∫ x in Ioi (0 : ℝ), kernel α z x) =
      -((S - ∑ i ∈ Finset.range 2, term α z i) + (S - ∑ i ∈ Finset.range 1, term α z i)) := by
    apply tendsto_nhds_unique hu
    refine ht.congr' (Eventually.of_forall fun n => ?_)
    have hint : ∀ k < n, IntervalIntegrable (kernel α z) volume (↑k) ↑(k+1 : ℕ) := by
      intro k _
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by exact_mod_cast Nat.le_succ k)]
      exact hi.mono_set fun x hx => (Nat.cast_nonneg k).trans_lt hx.1
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (a := fun k : ℕ => (k : ℝ)) hint
    simp only [Nat.cast_zero] at hsum
    dsimp only
    rw [← hsum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => (cell_terms α z k).symm
  have h0 : term α z 0 = 1 := by simp [term]
  have hz : term α z 1 = z := by simp [term]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, h0, hz] at he
  have hs' : 1 + z * (1 - ∫ x in Ioi (0 : ℝ), kernel α z x) / 2 = S := by
    linear_combination (-1 / 2 : ℂ) * he
  rwa [hs']

lemma inner_integrable :
    (∀ x : ℝ, 0 < x →
      IntegrableOn (fun t : ℝ => Real.exp (-t) * t ^ (x + 1)) (Ioi 0) ∧
      IntegrableOn (fun t : ℝ => t ^ (x + 1) * (Real.log t * Real.exp (-t))) (Ioi 0)) := by
  intro x hx
  constructor
  · by_contra h
    have he : moment x = 0 := integral_undef h
    rw [moment_eq hx.le] at he
    exact (Real.Gamma_pos_of_pos (by linarith : 0 < x + 2)).ne' he
  · by_contra h
    have he : logMoment x = 0 := integral_undef h
    have hp := (Real.log_pos (by linarith : 1 < x + 1)).trans_le (D_lower 2 (by norm_num) hx.le)
    simp [D, he] at hp

end LeRoy353251

theorem OMA.solution : type_of% @OMA.S_mo_353251_c2.main := by
  refine ⟨LeRoy353251.inner_integrable, ?_⟩
  intro α ha z
  exact LeRoy353251.representation α z ha
