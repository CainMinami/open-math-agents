import OMAStatements.S_mo_389694_c2
open Real MeasureTheory Filter Set OMA.S_mo_389694_c2
open scoped Topology

private lemma moment {s : ℝ} (hs : 0 < s) :
    (∫ t : ℝ in Ioi 0, t ^ 2 * exp (-(s * t))) = 2 / s ^ 3 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (by norm_num) hs
  have hG : Real.Gamma 3 = 2 := by norm_num
  rw [show (3 : ℝ) - 1 = ↑(2 : ℕ) by norm_num, hG,
    show (3 : ℝ) = ↑(3 : ℕ) by norm_num] at h
  simp only [Real.rpow_natCast] at h
  rw [h]
  ring

private lemma evaluate (f g : ℝ → ℝ) (a b v : ℝ)
    (split : ∀ t, t * f t = a * t ^ 2 + g t)
    (hc : Continuous g) (hb : ∀ t, 0 < t → |g t| ≤ 2)
    (hl : Tendsto g atTop (𝓝 b)) (hv : v = b * eulerMascheroniConstant) :
    Regularizes f a v := by
  have aux (s : ℝ) (hs : 0 < s) :
      IntegrableOn (fun t => t * f t * exp (-(s * t))) (Ioi 0) ∧
      s * (transform f s - 2 * a / s ^ 3) =
        ∫ u : ℝ in Ioi 0, g (s⁻¹ * u) * exp (-u) := by
    have hi : Integrable (fun t => t ^ 2 * exp (-(s * t))) (volume.restrict (Ioi 0)) := by
      by_contra hn
      have hz := integral_undef hn
      rw [moment hs] at hz
      exact (by positivity : (0 : ℝ) < 2 / s ^ 3).ne' hz
    have hj : Integrable (fun t => g t * exp (-(s * t))) (volume.restrict (Ioi 0)) := by
      have he : Integrable (fun t => exp (-(s * t))) (volume.restrict (Ioi 0)) := by
        simpa only [neg_mul, IntegrableOn] using integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) 0
      refine (he.const_mul 2).mono' (by fun_prop) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hb t ht) (exp_pos _).le
    have heq : (fun t => t * f t * exp (-(s * t))) =
        fun t => a * (t ^ 2 * exp (-(s * t))) + g t * exp (-(s * t)) := by
      funext t
      rw [split]
      ring
    unfold transform
    rw [heq]
    refine ⟨(hi.const_mul a).add hj, ?_⟩
    rw [integral_add (hi.const_mul a) hj, integral_const_mul, moment hs,
      show a * (2 / s ^ 3) = 2 * a / s ^ 3 by ring, add_comm, add_sub_cancel_right]
    have h := integral_comp_mul_left_Ioi' (fun u => g (s⁻¹ * u) * exp (-u)) 0 hs
    simpa only [inv_mul_cancel_left₀ hs.ne', mul_zero, smul_eq_mul] using h
  refine ⟨fun s hs => (aux s hs).1, b, ?_, hv⟩
  have hlim : Tendsto (fun s : ℝ => ∫ u : ℝ in Ioi 0, g (s⁻¹ * u) * exp (-u))
      (𝓝[>] 0) (𝓝 (∫ u : ℝ in Ioi 0, b * exp (-u))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun u => 2 * exp (-u))
      (.of_forall fun s => by fun_prop) ?_ ((integrableOn_exp_neg_Ioi 0).const_mul 2) ?_
    · filter_upwards [self_mem_nhdsWithin] with s hs
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      change 0 < s at hs
      change 0 < u at hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_right (hb _ (by positivity)) (exp_pos _).le
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      exact (hl.comp (tendsto_inv_nhdsGT_zero.atTop_mul_const hu)).mul_const _
  rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one] at hlim
  exact hlim.congr' (eventually_mem_nhdsWithin.mono fun s hs => (aux s hs).2.symm)

private lemma ratio (c : ℝ) (hc : -1 ≤ c) :
    Tendsto (fun t : ℝ => √(t ^ 2 + c) / t) atTop (𝓝 1) := by
  have h : Tendsto (fun t : ℝ => √(1 + c * (t⁻¹) ^ 2)) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add
      ((tendsto_inv_atTop_zero.pow 2).const_mul c)).sqrt
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have hp : 0 < t := by linarith
  rw [show 1 + c * (t⁻¹) ^ 2 = (t ^ 2 + c) / t ^ 2 by field_simp,
    Real.sqrt_div (by nlinarith : 0 ≤ t ^ 2 + c), Real.sqrt_sq hp.le]

private noncomputable def remH (c t : ℝ) := t * (√(t ^ 2 + c) - t)

private lemma remLimit (c : ℝ) (hc : -1 ≤ c) :
    Tendsto (remH c) atTop (𝓝 (c / 2)) := by
  have h := (tendsto_const_nhds (x := c)).div ((ratio c hc).add_const 1)
    (by norm_num : (1 : ℝ) + 1 ≠ 0)
  rw [one_add_one_eq_two] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
  have hp : 0 < t := by linarith
  have he := Real.sq_sqrt (by nlinarith : 0 ≤ t ^ 2 + c)
  unfold remH
  apply (div_eq_iff (by positivity)).2
  field_simp
  nlinarith [congrArg (fun x : ℝ => t * x) he]

private lemma remBound (c : ℝ) (hc : -1 ≤ c) (hc' : c ≤ 1) (t : ℝ) (ht : 0 < t) :
    |remH c t| ≤ 1 := by
  unfold remH
  by_cases h : 0 ≤ t ^ 2 + c
  · have he := Real.sq_sqrt h
    have hp := Real.sqrt_nonneg (t ^ 2 + c)
    rw [abs_mul, abs_of_pos ht]
    calc
      _ ≤ (√(t ^ 2 + c) + t) * |√(t ^ 2 + c) - t| := by gcongr; linarith
      _ = |c| := by
        rw [← abs_of_nonneg (show 0 ≤ √(t ^ 2 + c) + t by positivity), ← abs_mul]
        congr 1
        nlinarith
      _ ≤ 1 := abs_le.mpr ⟨hc, hc'⟩
  · rw [Real.sqrt_eq_zero_of_nonpos (le_of_not_ge h), abs_le]
    constructor <;> nlinarith

private lemma angle (u : ℝ) :
    (∫ t in (0 : ℝ)..sinh u, (√(1 + t ^ 2))⁻¹) = log (cosh u + sinh u) := by
  have hc : Continuous (fun t : ℝ => (√(1 + t ^ 2))⁻¹) := by
    exact Continuous.inv₀ (by fun_prop) (fun t => by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t _ => hasDerivAt_arsinh t) (hc.intervalIntegrable _ _)]
  simp [cosh_add_sinh]

theorem OMA.solution : type_of% @OMA.S_mo_389694_c2.main := by
  have hm := remLimit (-1) le_rfl
  have hb := remBound (-1) le_rfl (by norm_num)
  have hc : Continuous (remH (-1)) := by unfold remH; fun_prop
  refine ⟨?_, ?_, ?_, ?_, angle, ?_, ?_⟩
  · apply evaluate _ (remH (-1)) _ (-1 / 2) _ _ hc _ hm
    · ring
    · intro t; unfold remH; rw [sub_eq_add_neg (t ^ 2)]; ring
    · exact fun t ht => (hb t ht).trans (by norm_num)
  · apply evaluate _ (fun t => -remH (-1) t) _ _ _ _ hc.neg _ hm.neg
    · ring
    · intro t; unfold remH; rw [sub_eq_add_neg (t ^ 2)]; ring
    · intro t ht; rw [abs_neg]; exact (hb t ht).trans (by norm_num)
  · apply evaluate _ (fun t => -2 * remH (-1) t) _ _ _ _ (hc.const_mul (-2)) _
      (hm.const_mul (-2))
    · ring
    · intro t; unfold remH; rw [sub_eq_add_neg (t ^ 2)]; ring
    · intro t ht; rw [abs_mul]; norm_num; linarith [hb t ht]
  · have h := (ratio 1 (by norm_num)).inv₀ (by norm_num)
    simp only [inv_div, inv_one] at h
    apply evaluate _ (fun t => t / √(t ^ 2 + 1)) _ _ _ _ _ _ h
    · ring
    · intro t; rw [add_comm 1]; ring
    · exact Continuous.div (by fun_prop) (by fun_prop) (fun t => by positivity)
    · intro t ht
      rw [abs_of_pos (by positivity : 0 < t / √(t ^ 2 + 1)), div_le_iff₀ (by positivity)]
      nlinarith [Real.sq_sqrt (by positivity : 0 ≤ t ^ 2 + 1), Real.sqrt_nonneg (t ^ 2 + 1)]
  · simp only [cosh_add_sinh, log_exp]; exact tendsto_id
  · apply evaluate _ (remH 1) _ _ _ _ _ _ (remLimit 1 (by norm_num))
    · ring
    · intro t; unfold remH; ring
    · unfold remH; fun_prop
    · exact fun t ht => (remBound 1 (by norm_num) le_rfl t ht).trans (by norm_num)
