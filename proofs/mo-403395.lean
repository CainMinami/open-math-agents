import OMAStatements.S_mo_403395

noncomputable section

open Real Set MeasureTheory intervalIntegral

namespace OMA.S_mo_403395

def g (x : ℝ) : ℝ := -log (1 - sin x) / sin x

lemma sin_half_pos {t : ℝ} (h : 0 < t) (h' : t ≤ π / 2) : 0 < sin (t / 2) :=
  sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [pi_pos])

lemma g_integrable : IntervalIntegrable g volume 0 (π / 2) := by
  have h : AnalyticOnNhd ℝ (fun x => 1 - sin x) (uIcc 0 (π / 2)) :=
    analyticOnNhd_const.sub analyticOnNhd_sin
  refine ((intervalIntegrable_const (c := (1 : ℝ))).sub h.meromorphicOn.intervalIntegrable_log).mono_fun'
    (by unfold g; fun_prop : Measurable g).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [uIoc_of_le pi_div_two_pos.le] at hx
  have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])
  have ht := sub_nonneg.2 (sin_le_one x)
  have := negMulLog_le_one_sub_self ht
  rw [g, Real.norm_of_nonneg (div_nonneg (neg_nonneg.2 (log_nonpos ht (by linarith))) hs.le), div_le_iff₀ hs]
  simp only [negMulLog, Function.comp_apply] at this ⊢
  linarith

def rawKernel (x y : ℝ) : ℝ :=
  (4 * sin (x / 2) * sin (y / 2) * sin ((π - x - y) / 2))⁻¹

/- the support is where x, y and π - x - y are all below π / 2 -/
def kernel : ℝ × ℝ → ℝ :=
  indicator {p | p.1 < π / 2 ∧ p.2 < π / 2 ∧ π / 2 < p.1 + p.2} fun p => rawKernel p.1 p.2

lemma kernel_measurable : Measurable kernel :=
  Measurable.indicator (by unfold rawKernel; fun_prop) (measurableSet_setOfPred.2 (by fun_prop))

lemma kernel_swap (p : ℝ × ℝ) : kernel p.swap = kernel p :=
  indicator_eq_indicator (by simp [and_left_comm, add_comm])
    (by simp only [rawKernel, Prod.fst_swap, Prod.snd_swap]; ring_nf)

lemma kernel_reflect (x y : ℝ) : kernel (x, π - x - y) = kernel (x, y) :=
  indicator_eq_indicator (by simp; grind) (by simp only [rawKernel, sub_sub_cancel]; ring)

lemma kernel_off {x : ℝ} (hx : x ∉ Ioo 0 (π / 2)) (y : ℝ) : kernel (x, y) = 0 := by
  rw [kernel, indicator_of_notMem]
  rintro ⟨h, h1, h2⟩
  exact hx ⟨by dsimp at h1 h2; linarith, h⟩

lemma kernel_nonneg (p : ℝ × ℝ) : 0 ≤ kernel p :=
  indicator_nonneg (fun p hp => by
    have ⟨hx, hy, h⟩ := hp
    have := sin_half_pos (t := p.1) (by linarith) hx.le
    have := sin_half_pos (t := p.2) (by linarith) hy.le
    have := sin_half_pos (t := π - p.1 - p.2) (by linarith) (by linarith)
    unfold rawKernel
    positivity) p

lemma kernel_slice {x : ℝ} (hx : x < π / 2) (y : ℝ) :
    kernel (x, y) = indicator (Ioo (π / 2 - x) (π / 2)) (rawKernel x) y :=
  indicator_eq_indicator (by simp [hx, sub_lt_iff_lt_add', and_comm]) rfl

def cotHalf (y : ℝ) : ℝ := cos (y / 2) / sin (y / 2)

lemma rawKernel_eq_cot {x y : ℝ} (hx : x ∈ Ioo 0 (π / 2)) (hy : y ∈ Icc (π / 2 - x) (π / 2)) :
    rawKernel x y = (cotHalf y + cotHalf (π - x - y)) / (2 * sin x) := by
  have hxₛ := sin_half_pos hx.1 hx.2.le
  have hyₛ := sin_half_pos (t := y) (by linarith [hy.1, hx.2]) hy.2
  have hzₛ := sin_half_pos (t := π - x - y) (by linarith [hx.2, hy.2]) (by linarith [hy.1])
  have hcos : 0 < cos (x / 2) :=
    cos_pos_of_mem_Ioo ⟨by linarith [hx.1, pi_pos], by linarith [hx.2, pi_pos]⟩
  have hadd : cos (y / 2) * sin ((π - x - y) / 2) + sin (y / 2) * cos ((π - x - y) / 2) = cos (x / 2) := by
    rw [← sin_pi_div_two_sub (x / 2), show π / 2 - x / 2 = y / 2 + (π - x - y) / 2 by ring, sin_add]
    ring
  rw [rawKernel, cotHalf, cotHalf, div_add_div _ _ hyₛ.ne' hzₛ.ne', hadd,
    show sin x = 2 * sin (x / 2) * cos (x / 2) by rw [← sin_two_mul, mul_div_cancel₀ x two_ne_zero]]
  field_simp
  ring

lemma integral_kernel_marginal (x : ℝ) : (∫ y, kernel (x, y)) = indicator (Ioo 0 (π / 2)) g x := by
  by_cases hx : x ∈ Ioo 0 (π / 2)
  swap
  · simp [hx, kernel_off hx]
  have hab : π / 2 - x ≤ π / 2 := by linarith [hx.1]
  have hpos : ∀ y ∈ uIcc (π / 2 - x) (π / 2), 0 < sin (y / 2) := by
    rw [uIcc_of_le hab]
    exact fun y hy => sin_half_pos (by linarith [hy.1, hx.2]) hy.2
  have hc : IntervalIntegrable cotHalf volume (π / 2 - x) (π / 2) := by
    apply ContinuousOn.intervalIntegrable
    unfold cotHalf
    exact .div (by fun_prop) (by fun_prop) fun y hy => (hpos y hy).ne'
  have hc' : IntervalIntegrable (fun y => cotHalf (π - x - y)) volume (π / 2 - x) (π / 2) := by
    convert (hc.comp_sub_left (π - x)).symm using 1 <;> ring
  have hr : (∫ y in (π / 2 - x)..π / 2, cotHalf (π - x - y)) = ∫ y in (π / 2 - x)..π / 2, cotHalf y := by
    rw [integral_comp_sub_left]
    ring_nf
  have hF : ∀ y ∈ uIcc (π / 2 - x) (π / 2), log 2 + 2 * log (sin (y / 2)) = log (1 - cos y) := fun y hy => by
    rw [show 1 - cos y = 2 * sin (y / 2) ^ 2 by
        rw [sin_sq_eq_half_sub, mul_div_cancel₀ y two_ne_zero]; ring,
      log_mul two_ne_zero (pow_ne_zero 2 (hpos y hy).ne'), log_pow, Nat.cast_two]
  have hFTC : (∫ y in (π / 2 - x)..π / 2, cotHalf y) = -log (1 - sin x) := by
    rw [integral_eq_sub_of_hasDerivAt (f := fun y => log 2 + 2 * log (sin (y / 2))) (fun y hy => ?_) hc,
      hF _ right_mem_uIcc, hF _ left_mem_uIcc]
    · simp [cos_pi_div_two_sub]
    convert ((((hasDerivAt_id' y).div_const 2).sin.log (hpos y hy).ne').const_mul 2).const_add (log 2) using 1
    rw [cotHalf]
    ring
  have heq : EqOn (rawKernel x) (fun y => (cotHalf y + cotHalf (π - x - y)) / (2 * sin x))
      (uIcc (π / 2 - x) (π / 2)) :=
    uIcc_of_le hab ▸ fun _ hy => rawKernel_eq_cot hx hy
  simp only [kernel_slice hx.2, indicator_of_mem hx]
  rw [MeasureTheory.integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo, ← integral_of_le hab,
    intervalIntegral.integral_congr heq, intervalIntegral.integral_div, intervalIntegral.integral_add hc hc',
    hr, hFTC, g]
  ring

lemma kernel_integrable : Integrable kernel (volume.prod volume) := by
  refine (integrable_prod_iff kernel_measurable.aestronglyMeasurable).2 ⟨.of_forall fun x => ?_,
    ((integrable_indicator_iff measurableSet_Ioo).2
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le pi_div_two_pos.le).1 g_integrable)).congr
      (.of_forall fun x => by simp only [Real.norm_of_nonneg (kernel_nonneg _), integral_kernel_marginal])⟩
  by_cases hx : x ∈ Ioo 0 (π / 2)
  · refine .of_integral_ne_zero ?_
    have hs : 0 < sin x := sin_pos_of_pos_of_lt_pi hx.1 (by linarith [hx.2, pi_pos])
    have : sin x < 1 := (sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [hx.1, pi_pos]) le_rfl hx.2).trans_eq
      sin_pi_div_two
    rw [integral_kernel_marginal, indicator_of_mem hx]
    exact (div_pos (neg_pos.2 (log_neg (by linarith) (by linarith))) hs).ne'
  · simp [kernel_off hx]

lemma integral_kernel_weight_marginal (w : ℝ → ℝ)
    (hw : Integrable (fun p : ℝ × ℝ => w p.1 * kernel p) (volume.prod volume)) :
    (∫ p, w p.1 * kernel p ∂volume.prod volume) = ∫ x in 0..π / 2, w x * g x := by
  rw [integral_prod _ hw, integral_of_le pi_div_two_pos.le, integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_indicator measurableSet_Ioo]
  simp only [MeasureTheory.integral_const_mul, integral_kernel_marginal, indicator_mul_right]

lemma half_moment : 3 * (∫ x in 0..π / 2, x * g x) = π * ∫ x in 0..π / 2, g x := by
  have hX : Integrable (fun p : ℝ × ℝ => p.1 * kernel p) (volume.prod volume) := by
    refine (kernel_integrable.const_mul (π / 2)).mono'
      (measurable_fst.mul kernel_measurable).aestronglyMeasurable (.of_forall fun p => ?_)
    rw [norm_mul, Real.norm_of_nonneg (kernel_nonneg p)]
    by_cases hp : p.1 ∈ Ioo 0 (π / 2)
    · exact mul_le_mul_of_nonneg_right ((Real.norm_of_nonneg hp.1.le).trans_le hp.2.le) (kernel_nonneg p)
    · simp [show kernel p = 0 from kernel_off hp _]
  have hY : Integrable (fun p : ℝ × ℝ => p.2 * kernel p) (volume.prod volume) :=
    hX.swap.congr (.of_forall fun p => by simp [kernel_swap])
  have hK := kernel_integrable.const_mul π
  have hXY : (∫ p, p.1 * kernel p ∂volume.prod volume) = ∫ p, p.2 * kernel p ∂volume.prod volume :=
    (integral_prod_swap _).symm.trans (by simp [kernel_swap])
  have hZY : (∫ p, π * kernel p - p.1 * kernel p - p.2 * kernel p ∂volume.prod volume) =
      ∫ p, p.2 * kernel p ∂volume.prod volume := by
    rw [integral_prod, integral_prod _ hY]
    · congr 1
      ext x
      rw [← integral_sub_left_eq_self _ _ (π - x)]
      simp only [kernel_reflect]
      congr 1
      ext y
      ring
    · exact (hK.sub hX).sub hY
  rw [MeasureTheory.integral_sub, MeasureTheory.integral_sub hK hX, MeasureTheory.integral_const_mul,
    ← hXY] at hZY
  · have h1 := integral_kernel_weight_marginal (fun _ => 1) (by simpa using kernel_integrable)
    have h2 := integral_kernel_weight_marginal (fun x => x) hX
    simp only [one_mul] at h1
    rw [← h1, ← h2]
    linarith
  · exact hK.sub hX
  · exact hY

end OMA.S_mo_403395

open OMA.S_mo_403395 in
theorem OMA.solution : type_of% @OMA.S_mo_403395.main := by
  have e : f = fun x => -(x * g x) := by
    funext x
    unfold f g
    ring
  have e' : (fun x => f (π - x)) = fun x => -((π - x) * g x) := by
    simp only [e, g, sin_pi_sub]
  have h1 : IntervalIntegrable f volume 0 (π / 2) := by
    rw [e]
    exact (g_integrable.continuousOn_mul continuousOn_id).neg
  have h2 : IntervalIntegrable (fun x => f (π - x)) volume 0 (π / 2) := by
    rw [e']
    exact (g_integrable.continuousOn_mul (by fun_prop)).neg
  have h3 : IntervalIntegrable f volume (π / 2) π := by
    simpa [sub_half] using (h2.comp_sub_left π).symm
  have e2 : (∫ x in π / 2..π, f x) = ∫ x in 0..π / 2, f (π - x) := by
    simp [sub_half]
  have e3 : (∫ x in 0..π / 2, f x + f (π - x)) = ∫ x in 0..π / 2, -(π * g x) :=
    intervalIntegral.integral_congr fun x _ => by
      simp only [e, g, sin_pi_sub]
      ring
  change (∫ x in 0..π, f x) = 3 * ∫ x in 0..π / 2, f x
  rw [← integral_add_adjacent_intervals h1 h3, e2, ← intervalIntegral.integral_add h1 h2, e3]
  simp only [e, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul]
  linarith [half_moment]

end
