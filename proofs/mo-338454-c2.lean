import OMAStatements.S_mo_338454_c2

open MeasureTheory Set Filter
open scoped Topology

private noncomputable def J (T : ℝ) (g : ℝ → ℝ) (s : ℂ) : ℂ :=
  ∫ x : ℝ in Ioc 0 T, Complex.exp (-s * x) * (g x : ℂ)

private lemma parts {T : ℝ} (hT : 0 < T) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc 0 T)) (hg : Continuous g)
    (hd : ∀ x ∈ Ioo 0 T, HasDerivAt f (g x) x) (s : ℂ) :
    J T g s = Complex.exp (-s * T) * f T - f 0 + s * J T f s := by
  let E := fun x : ℝ => Complex.exp (-s * x)
  have he : Continuous E := by unfold E; fun_prop
  have he' : Continuous (fun x => -s * E x) := continuous_const.mul he
  have hdE (x : ℝ) : HasDerivAt E (-s * E x) x := by
    simpa [E, mul_comm] using (((hasDerivAt_id' x).ofReal_comp).const_mul (-s)).cexp
  have hv : ContinuousOn (fun x => (f x : ℂ)) (uIcc 0 T) := by
    rw [uIcc_of_le hT.le]
    exact Complex.continuous_ofReal.comp_continuousOn hf
  have hv' : Continuous (fun x => (g x : ℂ)) := by fun_prop
  have H := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    he.continuousOn hv (fun x _ => hdE x)
    (v' := fun x => (g x : ℂ))
    (fun x hx => (hd x (by simpa [min_eq_left hT.le, max_eq_right hT.le] using hx)).ofReal_comp)
    (he'.intervalIntegrable _ _) (hv'.intervalIntegrable _ _)
  simp only [mul_assoc, integral_const_mul, intervalIntegral.integral_of_le hT.le] at H
  unfold J
  simpa [E, sub_eq_add_neg] using H

private lemma entire {T : ℝ} {g : ℝ → ℝ} (hg : Continuous g) :
    Differentiable ℂ (J T g) := by
  intro z
  let D := fun (s : ℂ) (x : ℝ) => Complex.exp (-s * x) * (-1 * (x : ℂ)) * g x
  let B := fun x : ℝ => Real.exp (-(z.re - 1) * x) * ‖(-1 : ℂ) * x‖ * ‖(g x : ℂ)‖
  have hc (s : ℂ) : Continuous (fun x : ℝ => Complex.exp (-s * x) * (g x : ℂ)) := by fun_prop
  have hD : Continuous (D z) := by unfold D; fun_prop
  have hB : Continuous B := by unfold B; fun_prop
  have hs : {s : ℂ | z.re - 1 < s.re} ∈ 𝓝 z :=
    (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (s : ℂ) (x : ℝ) => Complex.exp (-s * x) * (g x : ℂ))
    (F' := D) (bound := B) (μ := volume.restrict (Ioc 0 T)) hs
    (.of_forall fun s => (hc s).aestronglyMeasurable) (hc z).integrableOn_Ioc
    hD.aestronglyMeasurable ?_ hB.integrableOn_Ioc ?_).2.differentiableAt
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    intro s h
    change z.re - 1 < s.re at h
    unfold D B
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.neg_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg h.le) hx.1.le))
      (norm_nonneg _)) (norm_nonneg _)
  · exact .of_forall fun x s _ =>
      ((((hasDerivAt_id' s).neg.mul_const (x : ℂ)).cexp).mul_const (g x : ℂ))

theorem OMA.solution : type_of% @OMA.S_mo_338454_c2.main := by
  rintro f σ₀ F hσ₀ hf0 _ _ hL ⟨n, G, hG, _, hF⟩
    ⟨T, g, h, hT, hf, hg, hh, hd, ht⟩
  have right (s : ℂ) (hs : 0 < s.re) : s * F s = J T g s := by
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    obtain ⟨hi, he⟩ := hL s hs
    rw [he, ← intervalIntegral.integral_interval_add_Ioi hi
      (hi.mono_set (Ioi_subset_Ioi hT.le)), intervalIntegral.integral_of_le hT.le]
    have tail : (∫ x : ℝ in Ioi T, Complex.exp (-s * x) * (f x : ℂ)) =
        Complex.exp (-s * T) / s * f T := by
      calc
        _ = ∫ x : ℝ in Ioi T, Complex.exp (-s * x) * (f T : ℂ) := by
          apply setIntegral_congr_fun measurableSet_Ioi
          intro x hx
          simp only [ht x (le_of_lt hx)]
        _ = _ := by
          rw [integral_mul_const, integral_exp_mul_complex_Ioi (by simpa using hs), neg_div_neg_eq]
    rw [tail, parts hT hf hg (fun x hx => (hd x hx).1), hf0, Complex.ofReal_zero]
    unfold J
    field_simp
    ring
  have eqG : EqOn G (fun s => s ^ n * J T g s) {s : ℂ | -σ₀ < s.re} := by
    have ha : Differentiable ℂ (fun s : ℂ => s ^ n * J T g s) :=
      (show Differentiable ℂ (fun s : ℂ => s ^ n) by fun_prop).mul (entire hg)
    refine hG.eqOn_of_preconnected_of_eventuallyEq (fun z _ => ha.analyticAt z)
      (convex_halfSpace_re_gt _).isPreconnected (z₀ := 1) (by simp; linarith) ?_
    filter_upwards [(isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_re).mem_nhds
      (x := (1 : ℂ)) (by simp)] with s hs
    change 0 < s.re at hs
    have hn : s ≠ 0 := by rintro rfl; simp at hs
    change G s = s ^ n * J T g s
    rw [← right s hs, ← mul_assoc, ← pow_succ, hF s (by linarith) hn,
      mul_div_cancel₀ _ (pow_ne_zero _ hn)]
  have full (s : ℂ) (hs : -σ₀ < s.re) (hn : s ≠ 0) : s * F s = J T g s := by
    rw [hF s hs hn, eqG hs, pow_succ]
    field_simp
  intro σ hσ
  let M := ∫ x : ℝ in Ioc 0 T, ‖Complex.exp (-(σ : ℂ) * x) * (h x : ℂ)‖
  have hM : 0 ≤ M := integral_nonneg fun _ => norm_nonneg _
  let A := Real.exp (-σ * T) * ‖(g T : ℂ)‖
  have hA : 0 ≤ A := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  refine ⟨M + (A + ‖(g 0 : ℂ)‖) + 1, by positivity, ?_⟩
  intro t ht'
  let s : ℂ := (σ : ℂ) + t * Complex.I
  have sr : s.re = σ := by simp [s]
  have st : |t| ≤ ‖s‖ := by simpa [s] using Complex.abs_im_le_norm s
  have hn : s ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one (ht'.trans st))
  have bound : ‖J T h s‖ ≤ M := by
    unfold J
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    unfold M
    apply setIntegral_congr_fun measurableSet_Ioc
    intro x _
    simp [Complex.norm_exp, Complex.mul_re, sr]
  have edge : ‖Complex.exp (-s * T) * g T‖ = A := by
    simp [A, Complex.norm_exp, Complex.mul_re, sr]
  have H : s * (s * F s) = J T h s - (Complex.exp (-s * T) * g T - g 0) := by
    rw [full s (sr.symm ▸ hσ) hn, parts hT hg.continuousOn hh (fun x hx => (hd x hx).2)]
    ring
  apply (le_div_iff₀ (pow_pos (zero_lt_one.trans_le ht') 2)).mpr
  calc
    ‖F s‖ * |t| ^ 2 ≤ ‖F s‖ * ‖s‖ ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) st _) (norm_nonneg _)
    _ = ‖s * (s * F s)‖ := by rw [norm_mul, norm_mul]; ring
    _ ≤ M + (A + ‖(g 0 : ℂ)‖) := by
      rw [H]
      exact (norm_sub_le _ _).trans (add_le_add bound
        ((norm_sub_le _ _).trans (by rw [edge])))
    _ ≤ _ := le_add_of_nonneg_right zero_le_one

