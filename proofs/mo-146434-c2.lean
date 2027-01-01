import OMAStatements.S_mo_146434_c2

namespace OMA.S_mo_146434_c2.Proof

open Filter Topology MeasureTheory Set

private lemma am_gm (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x * y) ≤ (x + y) / 2 := by
  have h1 : 0 ≤ (x - y) ^ 2 := sq_nonneg (x - y)
  have h2 : x * y ≤ ((x + y) / 2) ^ 2 := by nlinarith
  exact Real.sqrt_le_iff.mpr ⟨by linarith, h2⟩

private lemma agmA_zero (x y : ℝ) : agmA x y 0 = x := rfl
private lemma agmG_zero (x y : ℝ) : agmG x y 0 = y := rfl

private lemma agmA_succ (x y : ℝ) (n : ℕ) :
    agmA x y (n + 1) = (agmA x y n + agmG x y n) / 2 := by
  simp only [agmA, agmG, agmPair, Function.iterate_succ_apply', agmStep]

private lemma agmG_succ (x y : ℝ) (n : ℕ) :
    agmG x y (n + 1) = Real.sqrt (agmA x y n * agmG x y n) := by
  simp only [agmA, agmG, agmPair, Function.iterate_succ_apply', agmStep]

private lemma agm_nonneg (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (n : ℕ) :
    0 ≤ agmA x y n ∧ 0 ≤ agmG x y n := by
  induction n with
  | zero => exact ⟨hx, hy⟩
  | succ n ih =>
    rw [agmA_succ, agmG_succ]
    exact ⟨by linarith [ih.1, ih.2], Real.sqrt_nonneg _⟩

private lemma agm_pos (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (n : ℕ) :
    0 < agmA x y n ∧ 0 < agmG x y n := by
  induction n with
  | zero => exact ⟨hx, hy⟩
  | succ n ih =>
    rw [agmA_succ, agmG_succ]
    exact ⟨by linarith [ih.1, ih.2], Real.sqrt_pos.mpr (mul_pos ih.1 ih.2)⟩

private lemma agm_ge_one_order (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) {n : ℕ} (hn : 1 ≤ n) :
    agmG x y n ≤ agmA x y n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [agmA_succ, agmG_succ]
  have ⟨ha, hg⟩ := agm_nonneg x y hx hy m
  exact am_gm _ _ ha hg

private lemma agm_mono_step (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) {n : ℕ} (hn : 1 ≤ n) :
    agmG x y n ≤ agmG x y (n + 1) ∧
    agmG x y (n + 1) ≤ agmA x y (n + 1) ∧
    agmA x y (n + 1) ≤ agmA x y n := by
  have hle : agmG x y n ≤ agmA x y n := agm_ge_one_order x y hx hy hn
  have ⟨ha, hg⟩ := agm_nonneg x y hx hy n
  refine ⟨?_, ?_, ?_⟩
  · rw [agmG_succ]
    calc agmG x y n = Real.sqrt (agmG x y n * agmG x y n) := (Real.sqrt_mul_self hg).symm
      _ ≤ Real.sqrt (agmA x y n * agmG x y n) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hle hg)
  · rw [agmA_succ, agmG_succ]
    exact am_gm _ _ ha hg
  · rw [agmA_succ]
    linarith

private lemma agm_gap_bound (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    0 ≤ agmA x y (k + 1) - agmG x y (k + 1) ∧
    agmA x y (k + 1) - agmG x y (k + 1) ≤ (agmA x y 1 - agmG x y 1) * ((1 / 2 : ℝ) ^ k) := by
  induction k with
  | zero =>
    have hle := agm_ge_one_order x y hx hy (by omega : 1 ≤ 1)
    simp only [zero_add, pow_zero, mul_one]
    exact ⟨by linarith, le_rfl⟩
  | succ k ih =>
    have hm := agm_mono_step x y hx hy (by omega : 1 ≤ k + 1)
    refine ⟨by linarith [hm.2.1], ?_⟩
    have hstep : agmA x y (k + 2) - agmG x y (k + 2) ≤
        (agmA x y (k + 1) - agmG x y (k + 1)) * (1 / 2) := by
      have ha2 : agmA x y (k + 2) = (agmA x y (k + 1) + agmG x y (k + 1)) / 2 :=
        agmA_succ x y (k + 1)
      linarith [hm.1]
    calc agmA x y (k + 2) - agmG x y (k + 2)
        ≤ (agmA x y (k + 1) - agmG x y (k + 1)) * (1 / 2) := hstep
      _ ≤ ((agmA x y 1 - agmG x y 1) * ((1 / 2 : ℝ) ^ k)) * (1 / 2) :=
          mul_le_mul_of_nonneg_right ih.2 (by norm_num)
      _ = (agmA x y 1 - agmG x y 1) * ((1 / 2 : ℝ) ^ (k + 1)) := by ring

private lemma agm_converge (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ∃ z : ℝ, 0 ≤ z ∧
      Tendsto (agmA x y) atTop (𝓝 z) ∧
      Tendsto (agmG x y) atTop (𝓝 z) ∧
      (x = 0 ∨ y = 0 → z = 0) ∧
      (0 < x → 0 < y → 0 < z) := by
  have hanti : Antitone (fun k : ℕ => agmA x y (k + 1)) :=
    antitone_nat_of_succ_le (fun k => (agm_mono_step x y hx hy (by omega : 1 ≤ k + 1)).2.2)
  have hmonoG : Monotone (fun k : ℕ => agmG x y (k + 1)) :=
    monotone_nat_of_le_succ (fun k => (agm_mono_step x y hx hy (by omega : 1 ≤ k + 1)).1)
  have hbdd : BddBelow (range (fun k : ℕ => agmA x y (k + 1))) := by
    refine ⟨agmG x y 1, ?_⟩
    rintro _ ⟨k, rfl⟩
    calc agmG x y 1 ≤ agmG x y (k + 1) := hmonoG (Nat.zero_le k)
      _ ≤ agmA x y (k + 1) := agm_ge_one_order x y hx hy (by omega)
  let z := ⨅ k : ℕ, agmA x y (k + 1)
  have hA_shift : Tendsto (fun k : ℕ => agmA x y (k + 1)) atTop (𝓝 z) :=
    tendsto_atTop_ciInf hanti hbdd
  have hA : Tendsto (agmA x y) atTop (𝓝 z) :=
    (tendsto_add_atTop_iff_nat 1).mp hA_shift
  have hgap_tend : Tendsto (fun k : ℕ => agmA x y (k + 1) - agmG x y (k + 1)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => (agm_gap_bound x y hx hy k).1)
      (fun k => (agm_gap_bound x y hx hy k).2) ?_
    have hpow : Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [mul_zero] using hpow.const_mul (agmA x y 1 - agmG x y 1)
  have hG_shift : Tendsto (fun k : ℕ => agmG x y (k + 1)) atTop (𝓝 z) := by
    have h := hA_shift.sub hgap_tend
    simpa only [sub_zero, sub_sub_cancel] using h
  have hG : Tendsto (agmG x y) atTop (𝓝 z) :=
    (tendsto_add_atTop_iff_nat 1).mp hG_shift
  have hz_ge_g1 : agmG x y 1 ≤ z := by
    refine le_ciInf (fun k => ?_)
    calc agmG x y 1 ≤ agmG x y (k + 1) := hmonoG (Nat.zero_le k)
      _ ≤ agmA x y (k + 1) := agm_ge_one_order x y hx hy (by omega)
  have hz_nonneg : 0 ≤ z := (agm_nonneg x y hx hy 1).2.trans hz_ge_g1
  refine ⟨z, hz_nonneg, hA, hG, ?_, ?_⟩
  · intro h0
    have hg_zero : ∀ k : ℕ, agmG x y (k + 1) = 0 := by
      intro k
      induction k with
      | zero =>
        rw [agmG_succ, agmA_zero, agmG_zero]
        rcases h0 with rfl | rfl <;> simp
      | succ k ih =>
        rw [agmG_succ, ih, mul_zero, Real.sqrt_zero]
    have hG0 : Tendsto (fun k : ℕ => agmG x y (k + 1)) atTop (𝓝 0) := by
      simp_rw [hg_zero]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique hG_shift hG0
  · intro hxp hyp
    exact lt_of_lt_of_le (agm_pos x y hxp hyp 1).2 hz_ge_g1

private noncomputable def kernelK (a b t : ℝ) : ℝ :=
  (Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)))⁻¹

private lemma ellipticIntegrand_cont (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Continuous (fun θ : ℝ =>
      (Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2))⁻¹) := by
  have hpos : ∀ θ : ℝ, 0 < a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 := by
    intro θ
    set c := min (a ^ 2) (b ^ 2)
    have hc : 0 < c := lt_min (sq_pos_of_pos ha) (sq_pos_of_pos hb)
    have hge : c * (Real.cos θ ^ 2 + Real.sin θ ^ 2) ≤
        a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_right (min_le_left (a ^ 2) (b ^ 2)) (sq_nonneg (Real.cos θ))
      have h2 := mul_le_mul_of_nonneg_right (min_le_right (a ^ 2) (b ^ 2)) (sq_nonneg (Real.sin θ))
      linarith
    rw [Real.cos_sq_add_sin_sq, mul_one] at hge
    linarith
  refine Continuous.inv₀ ?_ (fun θ => (Real.sqrt_pos.mpr (hpos θ)).ne')
  fun_prop

private lemma ellipticI_symm (a b : ℝ) :
    ellipticI a b = ellipticI b a := by
  unfold ellipticI
  have h := intervalIntegral.integral_comp_sub_left
    (fun θ : ℝ => (Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2))⁻¹)
    (Real.pi / 2) (a := 0) (b := Real.pi / 2)
  rw [sub_self, sub_zero] at h
  rw [← h]
  refine intervalIntegral.integral_congr (fun θ _ => ?_)
  rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub, add_comm]

private lemma ellipticI_diag (a : ℝ) (ha : 0 < a) :
    ellipticI a a = Real.pi / (2 * a) := by
  unfold ellipticI
  have hcongr : ∀ θ : ℝ,
      (Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + a ^ 2 * Real.sin θ ^ 2))⁻¹ = a⁻¹ := by
    intro θ
    have hsum : a ^ 2 * Real.cos θ ^ 2 + a ^ 2 * Real.sin θ ^ 2 = a ^ 2 := by
      calc a ^ 2 * Real.cos θ ^ 2 + a ^ 2 * Real.sin θ ^ 2
          = a ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
        _ = a ^ 2 * 1 := by rw [Real.cos_sq_add_sin_sq]
        _ = a ^ 2 := mul_one _
    rw [hsum, Real.sqrt_sq ha.le]
  simp_rw [hcongr, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  field_simp

private lemma ellipticI_bounds (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a) :
    Real.pi / (2 * a) ≤ ellipticI a b ∧ ellipticI a b ≤ Real.pi / (2 * b) := by
  have hcont := ellipticIntegrand_cont a b ha hb
  have hpi : 0 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hpw : ∀ θ : ℝ,
      a⁻¹ ≤ (Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2))⁻¹ ∧
      (Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2))⁻¹ ≤ b⁻¹ := by
    intro θ
    have hlo : b ^ 2 ≤ a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 := by
      have hsq : b ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith) hba
      have h1 := mul_le_mul_of_nonneg_right hsq (sq_nonneg (Real.cos θ))
      have hcs := Real.cos_sq_add_sin_sq θ
      nlinarith
    have hhi : a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2 ≤ a ^ 2 := by
      have hsq : b ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith) hba
      have h1 := mul_le_mul_of_nonneg_right hsq (sq_nonneg (Real.sin θ))
      have hcs := Real.cos_sq_add_sin_sq θ
      nlinarith
    have hs_lo : b ≤ Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) := by
      calc b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb.le).symm
        _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt hlo
    have hs_hi : Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) ≤ a := by
      calc Real.sqrt _ ≤ Real.sqrt (a ^ 2) := Real.sqrt_le_sqrt hhi
        _ = a := Real.sqrt_sq ha.le
    exact ⟨inv_anti₀ (lt_of_lt_of_le hb hs_lo) hs_hi, inv_anti₀ hb hs_lo⟩
  constructor
  · have h := intervalIntegral.integral_mono_on hpi (intervalIntegrable_const (μ := volume))
      (hcont.intervalIntegrable _ _) (fun θ _ => (hpw θ).1)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    calc Real.pi / (2 * a) = Real.pi / 2 * a⁻¹ := by field_simp
      _ ≤ ellipticI a b := h
  · have h := intervalIntegral.integral_mono_on hpi (hcont.intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume)) (fun θ _ => (hpw θ).2)
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    calc ellipticI a b ≤ Real.pi / 2 * b⁻¹ := h
      _ = Real.pi / (2 * b) := by field_simp

private lemma ellipticI_pos (a b : ℝ) (ha : 0 < a) (hb : 0 < b) : 0 < ellipticI a b := by
  by_cases h : b ≤ a
  · have hlo := (ellipticI_bounds a b ha hb h).1
    exact lt_of_lt_of_le (div_pos Real.pi_pos (by linarith)) hlo
  · rw [ellipticI_symm]
    have hlo := (ellipticI_bounds b a hb ha (le_of_not_ge h)).1
    exact lt_of_lt_of_le (div_pos Real.pi_pos (by linarith)) hlo

private lemma ellipticI_eq_Ioi (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ellipticI a b = ∫ t in Ioi (0 : ℝ), kernelK a b t := by
  let f : ℝ → ℝ := fun θ => (Real.sqrt (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2))⁻¹
  have hpi : 0 ≤ Real.pi / 2 := by linarith [Real.pi_pos]
  have hstep1 : ellipticI a b = ∫ θ in Ioo (0 : ℝ) (Real.pi / 2), f θ := by
    unfold ellipticI
    rw [intervalIntegral.integral_of_le hpi, integral_Ioc_eq_integral_Ioo]
  let g : ℝ → ℝ := fun θ => b * Real.tan θ
  have himg : g '' Ioo (0 : ℝ) (Real.pi / 2) = Ioi (0 : ℝ) := by
    ext t
    simp only [mem_image, mem_Ioo, mem_Ioi, g]
    constructor
    · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
      exact mul_pos hb (Real.tan_pos_of_pos_of_lt_pi_div_two h0 h1)
    · intro ht
      refine ⟨Real.arctan (t / b), ?_, ?_⟩
      · constructor
        · exact Real.arctan_pos.mpr (div_pos ht hb)
        · exact Real.arctan_lt_pi_div_two _
      · rw [Real.tan_arctan]
        field_simp
  have hinj : InjOn g (Ioo (0 : ℝ) (Real.pi / 2)) := by
    intro θ₁ hθ₁ θ₂ hθ₂ heq
    have htan : Real.tan θ₁ = Real.tan θ₂ := mul_left_cancel₀ hb.ne' heq
    exact Real.strictMonoOn_tan.injOn
      ⟨by linarith [hθ₁.1, Real.pi_pos], hθ₁.2⟩
      ⟨by linarith [hθ₂.1, Real.pi_pos], hθ₂.2⟩ htan
  have hderiv : ∀ θ ∈ Ioo (0 : ℝ) (Real.pi / 2),
      HasDerivWithinAt g (b / Real.cos θ ^ 2) (Ioo (0 : ℝ) (Real.pi / 2)) θ := by
    intro θ hθ
    have hcos : Real.cos θ ≠ 0 :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩).ne'
    have ht := (Real.hasDerivAt_tan hcos).const_mul b
    have hderiv_eq : b * (1 / Real.cos θ ^ 2) = b / Real.cos θ ^ 2 := by ring
    exact hderiv_eq ▸ ht.hasDerivWithinAt
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hderiv hinj (kernelK a b)
  rw [himg] at hcov
  rw [hstep1, hcov]
  refine setIntegral_congr_fun measurableSet_Ioo (fun θ hθ => ?_)
  have hcos_pos : 0 < Real.cos θ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩
  have hderiv_pos : 0 < b / Real.cos θ ^ 2 := div_pos hb (sq_pos_of_pos hcos_pos)
  rw [smul_eq_mul, abs_of_pos hderiv_pos]
  dsimp only [f, g, kernelK]
  have hcos_ne : Real.cos θ ≠ 0 := hcos_pos.ne'
  have hrad : ((b * Real.tan θ) ^ 2 + a ^ 2) * ((b * Real.tan θ) ^ 2 + b ^ 2) =
      (b / Real.cos θ ^ 2) ^ 2 * (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) := by
    rw [Real.tan_eq_sin_div_cos]
    have hcs := Real.cos_sq_add_sin_sq θ
    have h1 : (b * (Real.sin θ / Real.cos θ)) ^ 2 + a ^ 2 =
        (a ^ 2 * Real.cos θ ^ 2 + b ^ 2 * Real.sin θ ^ 2) / Real.cos θ ^ 2 := by
      field_simp; ring
    have h2 : (b * (Real.sin θ / Real.cos θ)) ^ 2 + b ^ 2 =
        b ^ 2 / Real.cos θ ^ 2 := by
      have hsub : b ^ 2 * Real.sin θ ^ 2 + b ^ 2 * Real.cos θ ^ 2 = b ^ 2 := by
        calc b ^ 2 * Real.sin θ ^ 2 + b ^ 2 * Real.cos θ ^ 2
            = b ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
          _ = b ^ 2 * 1 := by rw [hcs]
          _ = b ^ 2 := mul_one _
      have : (b * (Real.sin θ / Real.cos θ)) ^ 2 + b ^ 2 =
          (b ^ 2 * Real.sin θ ^ 2 + b ^ 2 * Real.cos θ ^ 2) / Real.cos θ ^ 2 := by
        field_simp
      rw [this, hsub]
    rw [h1, h2]
    ring
  rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hderiv_pos.le, mul_inv]
  field_simp

private lemma kernelK_integrable (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    Integrable (kernelK a b) := by
  set c := min a b
  have hc : 0 < c := lt_min ha hb
  have hcont : Continuous (kernelK a b) := by
    refine Continuous.inv₀ ?_ (fun t => (Real.sqrt_pos.mpr
      (mul_pos (by positivity) (by positivity))).ne')
    fun_prop
  have hdom : Integrable (fun t : ℝ => c⁻¹ * (1 + (t / c) ^ 2)⁻¹ * c⁻¹) := by
    have h1 : Integrable (fun t : ℝ => (1 + (t / c) ^ 2)⁻¹) :=
      integrable_inv_one_add_sq.comp_div hc.ne'
    exact (h1.const_mul c⁻¹).mul_const c⁻¹
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun t => ?_)
  have hk_nonneg : 0 ≤ kernelK a b t := inv_nonneg.mpr (Real.sqrt_nonneg _)
  rw [Real.norm_of_nonneg hk_nonneg]
  have hle1 : t ^ 2 + c ^ 2 ≤ t ^ 2 + a ^ 2 := by
    have : c ^ 2 ≤ a ^ 2 := sq_le_sq' (by linarith [min_le_left a b]) (min_le_left a b)
    linarith
  have hle2 : t ^ 2 + c ^ 2 ≤ t ^ 2 + b ^ 2 := by
    have : c ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith [min_le_right a b]) (min_le_right a b)
    linarith
  have hprod : (t ^ 2 + c ^ 2) ^ 2 ≤ (t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2) := by
    rw [sq]
    exact mul_le_mul hle1 hle2 (by positivity) (by positivity)
  have hsq : t ^ 2 + c ^ 2 ≤ Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) := by
    calc t ^ 2 + c ^ 2 = Real.sqrt ((t ^ 2 + c ^ 2) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt _ := Real.sqrt_le_sqrt hprod
  have hinv : kernelK a b t ≤ (t ^ 2 + c ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) hsq
  calc kernelK a b t ≤ (t ^ 2 + c ^ 2)⁻¹ := hinv
    _ = c⁻¹ * (1 + (t / c) ^ 2)⁻¹ * c⁻¹ := by field_simp; ring

private lemma univ_eq_two_mul_Ioi (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∫ t : ℝ, kernelK a b t = 2 * ∫ t in Ioi (0 : ℝ), kernelK a b t := by
  have hint := kernelK_integrable a b ha hb
  have hsplit : ∫ t : ℝ, kernelK a b t =
      (∫ t in Iic (0 : ℝ), kernelK a b t) + ∫ t in Ioi (0 : ℝ), kernelK a b t := by
    rw [← setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
      hint.integrableOn hint.integrableOn, Iic_union_Ioi, setIntegral_univ]
  have hIic : ∫ t in Iic (0 : ℝ), kernelK a b t = ∫ t in Ioi (0 : ℝ), kernelK a b t := by
    rw [integral_Iic_eq_integral_Iio]
    have himg : (fun t : ℝ => -t) '' Ioi (0 : ℝ) = Iio (0 : ℝ) := by
      ext t; simp only [mem_image, mem_Ioi, mem_Iio]
      exact ⟨fun ⟨u, hu, h⟩ => by linarith, fun ht => ⟨-t, by linarith, by ring⟩⟩
    have hinj : InjOn (fun t : ℝ => -t) (Ioi (0 : ℝ)) := fun _ _ _ _ h => neg_injective h
    have hderiv : ∀ t ∈ Ioi (0 : ℝ),
        HasDerivWithinAt (fun x : ℝ => -x) (-1) (Ioi (0 : ℝ)) t :=
      fun t _ => (hasDerivAt_neg t).hasDerivWithinAt
    have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi hderiv hinj (kernelK a b)
    rw [himg] at hcov
    rw [hcov]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t _ => ?_)
    simp only [abs_neg, abs_one, one_smul, kernelK, neg_sq]
  linarith

private lemma ellipticI_step (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ellipticI a b = ellipticI ((a + b) / 2) (Real.sqrt (a * b)) := by
  set a' := (a + b) / 2
  set b' := Real.sqrt (a * b)
  have ha' : 0 < a' := by show 0 < (a + b) / 2; linarith
  have hb' : 0 < b' := Real.sqrt_pos.mpr (mul_pos ha hb)
  let g : ℝ → ℝ := fun t => (t - a * b / t) / 2
  have himg : g '' Ioi (0 : ℝ) = univ := by
    ext s
    simp only [mem_image, mem_Ioi, mem_univ, iff_true, g]
    set r := Real.sqrt (s ^ 2 + a * b)
    have hr_sq : r ^ 2 = s ^ 2 + a * b := Real.sq_sqrt (by positivity)
    have hr_gt : |s| < r := by
      have h1 : |s| ^ 2 < r ^ 2 := by rw [sq_abs, hr_sq]; nlinarith [mul_pos ha hb]
      nlinarith [abs_nonneg s, Real.sqrt_nonneg (s ^ 2 + a * b)]
    have ht_pos : 0 < s + r := by linarith [neg_le_abs s, le_abs_self s, abs_lt.mp (show |s| < r from hr_gt)]
    refine ⟨s + r, ht_pos, ?_⟩
    have hmul : (s + r) * (r - s) = a * b := by linarith [hr_sq]
    have hdiv : a * b / (s + r) = r - s := by
      rw [← hmul, mul_div_cancel_left₀ _ ht_pos.ne']
    rw [hdiv]
    ring
  have hinj : InjOn g (Ioi (0 : ℝ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have ht1 : 0 < t₁ := ht₁
    have ht2 : 0 < t₂ := ht₂
    have h1 : t₁ - a * b / t₁ = t₂ - a * b / t₂ := by dsimp only [g] at heq; linarith
    have h2 : (t₁ - t₂) * (t₁ * t₂ + a * b) = 0 := by
      have hne1 : t₁ ≠ 0 := ht1.ne'
      have hne2 : t₂ ≠ 0 := ht2.ne'
      have hmul := congrArg (fun x => x * (t₁ * t₂)) h1
      field_simp at hmul
      linarith
    have hpos : 0 < t₁ * t₂ + a * b := by positivity
    rcases mul_eq_zero.mp h2 with hsub | hbad
    · linarith
    · linarith
  have hderiv : ∀ t ∈ Ioi (0 : ℝ),
      HasDerivWithinAt g ((1 + a * b / t ^ 2) / 2) (Ioi (0 : ℝ)) t := by
    intro t ht
    have hne : t ≠ 0 := (show 0 < t from ht).ne'
    have hd1 : HasDerivAt (fun x : ℝ => x) 1 t := hasDerivAt_id t
    have hd2 : HasDerivAt (fun x : ℝ => a * b / x) (a * b * -(t ^ 2)⁻¹) t := by
      have h := (hasDerivAt_inv hne).const_mul (a * b)
      have hfun : (fun x : ℝ => a * b / x) = fun y : ℝ => a * b * y⁻¹ :=
        funext (fun x => div_eq_mul_inv (a * b) x)
      rwa [hfun]
    have hd3 := (hd1.sub hd2).div_const 2
    have hdeq : (1 - a * b * -(t ^ 2)⁻¹) / 2 = (1 + a * b / t ^ 2) / 2 := by ring
    exact hdeq ▸ hd3.hasDerivWithinAt
  have hcov := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hderiv hinj (kernelK a' b')
  rw [himg, setIntegral_univ] at hcov
  have hcongr : ∫ t in Ioi (0 : ℝ), |(1 + a * b / t ^ 2) / 2| • kernelK a' b' (g t) =
      2 * ∫ t in Ioi (0 : ℝ), kernelK a b t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi (fun t ht => ?_)
    have ht_pos : 0 < t := ht
    have ht_ne : t ≠ 0 := ht_pos.ne'
    have hd_pos : 0 < (1 + a * b / t ^ 2) / 2 := by positivity
    rw [smul_eq_mul, abs_of_pos hd_pos]
    dsimp only [kernelK, g]
    have hfac1 : ((t - a * b / t) / 2) ^ 2 + a' ^ 2 =
        (t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2) / (4 * t ^ 2) := by
      dsimp only [a']
      field_simp
      ring
    have hfac2 : ((t - a * b / t) / 2) ^ 2 + b' ^ 2 =
        (t ^ 2 + a * b) ^ 2 / (4 * t ^ 2) := by
      have hb'_sq : b' ^ 2 = a * b := Real.sq_sqrt (mul_pos ha hb).le
      rw [hb'_sq]
      field_simp
      ring
    rw [hfac1, hfac2]
    have hrad : (t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2) / (4 * t ^ 2) *
        ((t ^ 2 + a * b) ^ 2 / (4 * t ^ 2)) =
        ((t ^ 2 + a * b) / (4 * t ^ 2)) ^ 2 * ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) := by
      ring
    have hcoef_pos : 0 < (t ^ 2 + a * b) / (4 * t ^ 2) := by positivity
    rw [hrad, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hcoef_pos.le, mul_inv]
    have hsq_pos : 0 < Real.sqrt ((t ^ 2 + a ^ 2) * (t ^ 2 + b ^ 2)) :=
      Real.sqrt_pos.mpr (by positivity)
    have hd_eq : (1 + a * b / t ^ 2) / 2 = 2 * ((t ^ 2 + a * b) / (4 * t ^ 2)) := by
      field_simp
      ring
    rw [hd_eq]
    field_simp
  have h1 : 2 * ellipticI a' b' = 2 * ellipticI a b := by
    rw [ellipticI_eq_Ioi a' b' ha' hb', ← univ_eq_two_mul_Ioi a' b' ha' hb', hcov, hcongr,
      ← ellipticI_eq_Ioi a b ha hb]
  linarith

private lemma ellipticI_iter (x y : ℝ) (hx : 0 < x) (hy : 0 < y) (n : ℕ) :
    ellipticI (agmA x y n) (agmG x y n) = ellipticI x y := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [agmA_succ, agmG_succ, ← ellipticI_step _ _ (agm_pos x y hx hy n).1 (agm_pos x y hx hy n).2,
      ih]

private lemma ellipticI_agm_formula (x y z : ℝ) (hx : 0 < x) (hy : 0 < y)
    (hA : Tendsto (agmA x y) atTop (𝓝 z)) (hG : Tendsto (agmG x y) atTop (𝓝 z))
    (hz : 0 < z) :
    z = Real.pi / 2 * (ellipticI x y)⁻¹ ∧ ellipticI x y = Real.pi / (2 * z) := by
  have hlo : ∀ k : ℕ, Real.pi / (2 * agmA x y (k + 1)) ≤ ellipticI x y := by
    intro k
    have ⟨ha, hg⟩ := agm_pos x y hx hy (k + 1)
    have hle := agm_ge_one_order x y hx.le hy.le (by omega : 1 ≤ k + 1)
    rw [← ellipticI_iter x y hx hy (k + 1)]
    exact (ellipticI_bounds _ _ ha hg hle).1
  have hhi : ∀ k : ℕ, ellipticI x y ≤ Real.pi / (2 * agmG x y (k + 1)) := by
    intro k
    have ⟨ha, hg⟩ := agm_pos x y hx hy (k + 1)
    have hle := agm_ge_one_order x y hx.le hy.le (by omega : 1 ≤ k + 1)
    rw [← ellipticI_iter x y hx hy (k + 1)]
    exact (ellipticI_bounds _ _ ha hg hle).2
  have hA_shift : Tendsto (fun k : ℕ => agmA x y (k + 1)) atTop (𝓝 z) :=
    (tendsto_add_atTop_iff_nat 1).mpr hA
  have hG_shift : Tendsto (fun k : ℕ => agmG x y (k + 1)) atTop (𝓝 z) :=
    (tendsto_add_atTop_iff_nat 1).mpr hG
  have htend_lo : Tendsto (fun k : ℕ => Real.pi / (2 * agmA x y (k + 1))) atTop
      (𝓝 (Real.pi / (2 * z))) :=
    tendsto_const_nhds.div (hA_shift.const_mul 2) (by linarith)
  have htend_hi : Tendsto (fun k : ℕ => Real.pi / (2 * agmG x y (k + 1))) atTop
      (𝓝 (Real.pi / (2 * z))) :=
    tendsto_const_nhds.div (hG_shift.const_mul 2) (by linarith)
  have hle_I : Real.pi / (2 * z) ≤ ellipticI x y :=
    le_of_tendsto htend_lo (Eventually.of_forall hlo)
  have hI_le : ellipticI x y ≤ Real.pi / (2 * z) :=
    ge_of_tendsto htend_hi (Eventually.of_forall hhi)
  have hI_eq : ellipticI x y = Real.pi / (2 * z) := le_antisymm hI_le hle_I
  have hI_pos : 0 < ellipticI x y := ellipticI_pos x y hx hy
  refine ⟨?_, hI_eq⟩
  rw [hI_eq]
  field_simp

end OMA.S_mo_146434_c2.Proof

theorem OMA.solution : type_of% @OMA.S_mo_146434_c2.main := by
  open OMA.S_mo_146434_c2.Proof in
  refine ⟨am_gm, ?_, ?_⟩
  · intro x y hx hy
    obtain ⟨z, hz0, hA, hG, hzero, hpos⟩ := agm_converge x y hx hy
    refine ⟨z, hz0, hA, hG, fun n hn => agm_mono_step x y hx hy hn, hzero, ?_⟩
    intro hxp hyp
    have hzp := hpos hxp hyp
    exact ⟨hzp, ellipticI_agm_formula x y z hxp hyp hA hG hzp⟩
  · intro a b ha hb
    have hstep := ellipticI_step a b ha hb
    refine ⟨ellipticI_pos a b ha hb, ellipticI_symm a b, ellipticI_diag a ha, ?_, hstep⟩
    rw [hstep, ellipticI_symm]
