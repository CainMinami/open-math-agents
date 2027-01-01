import OMAStatements.S_mo_376074_c2
open MeasureTheory ProbabilityTheory Set Filter
open OMA.S_mo_376074_c2
noncomputable section

private def K (t r : ℝ) := Real.exp (-((t * r) ^ 2))

private lemma avg (t : ℝ) (ht : 0 < t) :
    (∫ y in (0 : ℝ)..1, K t y) = E t / t := by
  apply (eq_div_iff ht.ne').2
  rw [mul_comm]
  simpa [K, E, smul_eq_mul] using
    intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
      (fun y : ℝ => Real.exp (-(y ^ 2))) t

private lemma posAvg (t : ℝ) (ht : 0 < t) : 0 < E t / t := by
  rw [← avg t ht]
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => (0 : ℝ)) (g := K t) zero_lt_one continuousOn_const
    (by unfold K; fun_prop) (fun x _ => (Real.exp_pos _).le)
    ⟨0, left_mem_Icc.mpr zero_le_one, Real.exp_pos _⟩
  simpa using h

private lemma halfSq (t r : ℝ) : K (t / Real.sqrt 2) r ^ 2 = K t r := by
  unfold K
  rw [sq, ← Real.exp_add]
  congr 1
  rw [mul_pow, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

private lemma gap (t : ℝ) (ht : 0 < t) :
    (E (t / Real.sqrt 2) / (t / Real.sqrt 2)) ^ 2 < E t / t := by
  let u := t / Real.sqrt 2
  have hu : 0 < u := by unfold u; positivity
  let m := E u / u
  have hex : ∃ x ∈ Icc (0:ℝ) 1, K u x ≠ m := by
    by_contra! h
    have he := (h 1 (right_mem_Icc.mpr zero_le_one)).trans
      (h 0 (left_mem_Icc.mpr zero_le_one)).symm
    simp [K, Real.exp_eq_one_iff, hu.ne'] at he
  obtain ⟨x,hx,hne⟩ := hex
  have hs (r : ℝ) : K u r ^ 2 = K t r := halfSq t r
  have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun r => 2*m*K u r) (g := fun r => K t r + m^2) zero_lt_one
    (by unfold K; fun_prop) (by unfold K; fun_prop)
    (fun r _ => by nlinarith [hs r, sq_nonneg (K u r - m)])
    ⟨x,hx,by nlinarith [hs x, sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]⟩
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (by unfold K; exact Continuous.intervalIntegrable (by fun_prop) _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, avg u hu, avg t ht,
    smul_eq_mul, sub_zero, one_mul] at h
  change m ^ 2 < _
  change 2*m*m < E t / t + m^2 at h
  linarith

private instance cubeProb (n : ℕ) : IsProbabilityMeasure (cube n) := by
  have : IsProbabilityMeasure (volume.restrict (Ioc (0:ℝ) 1)) :=
    ⟨by simp⟩
  unfold cube
  infer_instance

private lemma evalCube (t : ℝ) (ht : 0 < t) (n : ℕ) :
    (∫ x, K t (radius x) ∂cube n) = (E t / t)^n := by
  have h (x : Fin n → ℝ) : K t (radius x) = ∏ i, K t (x i) := by
    unfold K radius
    rw [← Real.exp_sum, mul_pow, Real.sq_sqrt (by positivity)]
    simp_rw [mul_pow, Finset.sum_neg_distrib, ← Finset.mul_sum]
  simp_rw [h]
  have : IsProbabilityMeasure (volume.restrict (Ioc (0:ℝ) 1)) := ⟨by simp⟩
  unfold cube
  rw [integral_fintype_prod_eq_pow (K t), Fintype.card_fin, ← avg t ht,
    intervalIntegral.integral_of_le zero_le_one]

private lemma evalPairing (t : ℝ) (n : ℕ) (s : Set (Fin n → ℝ)) :
    pairing t n s = ↑(∫ x in s, K t (radius x) ∂cube n) := by
  unfold pairing
  rw [integral_integral_swap, ← integral_complex_ofReal]
  · apply integral_congr_ae
    filter_upwards with x
    rw [← charFun_apply_real, charFun_gaussianReal]
    unfold K
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  · refine Integrable.of_bound ?_ 1 ?_
    · apply Continuous.aestronglyMeasurable
      unfold Function.uncurry radius
      fun_prop
    · filter_upwards with x
      simp [Function.uncurry, Complex.norm_exp]

private lemma intK (t : ℝ) (n : ℕ) :
    Integrable (fun x => K t (radius x)) (cube n) := by
  apply Integrable.of_bound (Continuous.aestronglyMeasurable (by unfold K radius; fun_prop)) 1
  filter_upwards with x
  rw [K, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))

private lemma bounds (t : ℝ) (ht : 0 < t) (n : ℕ) :
    let z := E t / t
    let q := (E (t / Real.sqrt 2) / (t / Real.sqrt 2)) / Real.sqrt z
    pairing t n univ = (z : ℂ) ^ n ∧
    (cube n).real (innerBall t n) ≤ q ^ n ∧
    ‖pairing t n (innerBall t n) / (z : ℂ) ^ n - 1‖ ≤ q ^ n := by
  intro z q
  let u := t / Real.sqrt 2
  let a := Real.sqrt z ^ n
  let b := (E u / u) ^ n
  let s := innerBall t n
  have hz : 0 < z := posAvg t ht
  have ha : 0 < a := by unfold a; positivity
  have ha2 : a ^ 2 = z ^ n := by
    unfold a
    rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt hz.le]
  have hq : q ^ n = b / a := div_pow _ _ _
  have hs : MeasurableSet s := by
    unfold s innerBall radius
    exact measurableSet_le measurable_const (by fun_prop)
  have hu : 0 < u := by unfold u; positivity
  have hsub (v : Set (Fin n → ℝ)) :
      (∫ x in v, K u (radius x) ∂cube n) ≤ b := by
    rw [show b = _ from (evalCube u hu n).symm]
    exact setIntegral_le_integral (intK u n) (Eventually.of_forall fun _ => (Real.exp_pos _).le)
  have he (x : Fin n → ℝ) : K u (radius x) ^ 2 = K t (radius x) := halfSq _ _
  rw [hq, evalPairing, Measure.restrict_univ, evalCube t ht, Complex.ofReal_pow]
  refine ⟨rfl, ?_, ?_⟩
  · apply (le_div_iff₀ ha).2
    rw [← smul_eq_mul, ← setIntegral_const]
    apply le_trans _ (hsub s)
    apply setIntegral_mono_on (integrable_const _) (intK u n).integrableOn hs
    intro x hx
    change z ^ n ≤ K t (radius x) at hx
    have hp : 0 < K u (radius x) := Real.exp_pos _
    nlinarith [he x]
  · have hc : (∫ x in sᶜ, K t (radius x) ∂cube n) ≤ a * b := by
      apply le_trans _ (mul_le_mul_of_nonneg_left (hsub sᶜ) ha.le)
      rw [← integral_const_mul]
      apply setIntegral_mono_on (intK t n).integrableOn
        ((intK u n).const_mul a).integrableOn hs.compl
      intro x hx
      change ¬ z ^ n ≤ K t (radius x) at hx
      have hp : 0 < K u (radius x) := Real.exp_pos _
      have hl : K u (radius x) ≤ a := by nlinarith [he x]
      rw [← he, sq]
      exact mul_le_mul_of_nonneg_right hl hp.le
    have hpos : 0 ≤ ∫ x in sᶜ, K t (radius x) ∂cube n :=
      integral_nonneg fun _ => (Real.exp_pos _).le
    have hsum := integral_add_compl hs (intK t n)
    rw [evalCube t ht] at hsum
    rw [evalPairing, ← Complex.ofReal_pow, ← Complex.ofReal_div, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    change |(∫ x in s, K t (radius x) ∂cube n) / z ^ n - 1| ≤ _
    rw [div_sub_one (pow_pos hz n).ne', abs_div, abs_of_pos (pow_pos hz n)]
    apply (div_le_iff₀ (pow_pos hz n)).2
    rw [← ha2, sq, ← mul_assoc, div_mul_cancel₀ _ ha.ne', mul_comm b]
    change (∫ x in s, K t (radius x) ∂cube n) + _ = z ^ n at hsum
    rw [← ha2, sq] at hsum
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem OMA.solution : type_of% @OMA.S_mo_376074_c2.main := by
  intro t ht z q
  have hz : 0 < z := posAvg t ht
  have hp := posAvg (t / Real.sqrt 2) (by positivity)
  have hq : 0 < q := div_pos hp (Real.sqrt_pos.mpr hz)
  have hl : q < 1 := by
    apply (div_lt_one (Real.sqrt_pos.mpr hz)).2
    have hg := gap t ht
    change _ < z at hg
    nlinarith [Real.sq_sqrt hz.le, Real.sqrt_pos.mpr hz]
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one hq.le hl
  refine ⟨hz, ⟨hq, hl⟩, bounds t ht, ?_, ?_⟩
  · exact squeeze_zero (fun _ => measureReal_nonneg) (fun n => (bounds t ht n).2.1) hlim
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (bounds t ht n).2.2) hlim

end
