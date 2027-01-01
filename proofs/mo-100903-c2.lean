import OMAStatements.S_mo_100903_c2

/-!
对固定频率 t，按第一步分解中心化后的特征函数。记 m 为所求边界，
k 为剩余距离，将特征函数与 exp(-σ² t² k / (2m)) 比较。
由漂移与方差公式，单步递推误差的前两阶系数为零，故误差为 o(1/m)。
正水平增量保证最多累积 m 次误差，停止时只需处理有限个可能的越界量。
最后用 Lévy 连续性定理得到概率测度的弱收敛。
-/

open OMA.S_mo_100903_c2 MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped Topology

noncomputable section
namespace DirectedWalk

variable {S : Finset (ℤ × ℤ)} (μ : PMF S)

private lemma mass : ∑ s, μ s = 1 := by
  simpa only [tsum_fintype] using μ.tsum_coe

private lemma total : ∑ s, (μ s).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun s _ => μ.apply_ne_top s), mass, ENNReal.toReal_one]

private def wt (s : S) : ℂ := (μ s).toReal

private lemma totalC : ∑ s, wt μ s = 1 := by
  simp only [wt, ← Complex.ofReal_sum, total, Complex.ofReal_one]

private lemma paths (n : ℕ) : (∑ p : Fin n → S, ∏ i, μ (p i)) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin n) (s : S) => μ s)]
  simp only [mass, Finset.prod_const_one]

private lemma mean_pos (hp : ∀ s : S, 0 < s.val.1) :
    0 < mean μ (fun s => s.val.1) := by
  calc
    0 < (1 : ℝ) := one_pos
    _ = ∑ s, (μ s).toReal := (total μ).symm
    _ ≤ _ := Finset.sum_le_sum fun s _ =>
      le_mul_of_one_le_right ENNReal.toReal_nonneg (by exact_mod_cast (show 1 ≤ s.val.1 from hp s))

private lemma var_nonneg (hp : ∀ s : S, 0 < s.val.1) : 0 ≤ varianceRate μ := by
  exact div_nonneg (Finset.sum_nonneg fun _ _ => mul_nonneg ENNReal.toReal_nonneg
    (sq_nonneg _)) (mean_pos μ hp).le

private def scale (m : ℕ) : ℝ := (Real.sqrt m)⁻¹

private lemma scale_lim : Tendsto scale atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

private lemma scale_sq {m : ℕ} (hm : 0 < m) : (m : ℝ) * scale m ^ 2 = 1 := by
  rw [scale, inv_pow, Real.sq_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]

private def arg (a b : ℂ) (m : ℕ) := (scale m : ℂ) * (a + (scale m : ℂ) * b)

/- 步长 h = 1/√m。对每一个可能的增量，先减去一阶项，再取二阶极限。 -/
private lemma expansion (a b : ℂ) :
    Tendsto (fun m : ℕ => (m : ℂ) *
      (Complex.exp (arg a b m) - 1 - (scale m : ℂ) * a)) atTop (𝓝 (b + a^2 / 2)) := by
  have hh : Tendsto (fun m => (scale m : ℂ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto 0).comp scale_lim
  have hu : Tendsto (fun m => a + (scale m : ℂ) * b) atTop (𝓝 a) := by
    simpa using (hh.mul_const b).const_add a
  have hz : Tendsto (arg a b) atTop (𝓝 0) := by
    unfold arg
    simpa only [zero_mul] using hh.mul hu
  have he : ∀ᶠ m : ℕ in atTop, (m : ℂ) * (scale m : ℂ)^2 = 1 := by
    filter_upwards [eventually_gt_atTop 0] with m hm
    exact_mod_cast scale_sq hm
  have hz2 : Tendsto (fun m : ℕ => (m : ℂ) * arg a b m ^ 2) atTop (𝓝 (a^2)) := by
    apply (hu.pow 2).congr'
    filter_upwards [he] with m hm
    rw [arg, mul_pow, ← mul_assoc, hm, one_mul]
  have hr := ((isBigO_refl (fun m : ℕ => (m : ℂ)) atTop).mul_isLittleO
    ((Complex.exp_sub_sum_range_succ_isLittleO_pow 2).comp_tendsto hz)).tendsto_zero_of_tendsto hz2
  have hl := (hr.add_const b).add (hz2.div_const 2)
  rw [zero_add] at hl
  apply hl.congr'
  filter_upwards [he] with m hm
  simp only [Function.comp_apply, Finset.sum_range_succ, Finset.sum_range_zero,
    pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_succ, Nat.cast_one,
    zero_add, mul_one, div_one]
  unfold arg
  linear_combination -b * hm

private def rate (t : ℝ) := varianceRate μ * t ^ 2 / 2

private def lin (t : ℝ) (s : S) : ℂ :=
  ↑(t * ((s.val.2 : ℝ) - drift μ * s.val.1)) * Complex.I

private def quad (t : ℝ) (s : S) : ℂ := ↑(rate μ t * (s.val.1 : ℝ))

private lemma linear_zero (hp : ∀ s : S, 0 < s.val.1) (t : ℝ) :
    ∑ s, wt μ s * lin μ t s = 0 := by
  calc
    _ = (↑(t * (mean μ (fun s => s.val.2) -
        drift μ * mean μ (fun s => s.val.1))) : ℂ) * Complex.I := by
      simp only [mean, Finset.mul_sum, ← Finset.sum_sub_distrib,
        Complex.ofReal_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s _
      unfold wt lin
      push_cast
      ring
    _ = 0 := by
      rw [drift, div_mul_cancel₀ _ (mean_pos μ hp).ne', sub_self]
      simp

private lemma quadratic_zero (hp : ∀ s : S, 0 < s.val.1) (t : ℝ) :
    ∑ s, wt μ s * (quad μ t s + lin μ t s ^ 2 / 2) = 0 := by
  calc
    _ = (Complex.ofReal ((varianceRate μ * mean μ (fun s => s.val.1) -
        mean μ (fun s => ((s.val.2 : ℝ) - drift μ * s.val.1)^2)) * (t ^ 2 / 2)) : ℂ) := by
      simp only [mean, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_mul,
        Complex.ofReal_sum]
      apply Finset.sum_congr rfl
      intro s _
      unfold wt quad rate lin
      rw [mul_pow _ Complex.I, Complex.I_sq]
      push_cast
      ring
    _ = 0 := by
      rw [varianceRate, div_mul_cancel₀ _ (mean_pos μ hp).ne', sub_self]
      simp

private def defect (t : ℝ) (m : ℕ) : ℂ :=
  (∑ s, wt μ s * Complex.exp (arg (lin μ t s) (quad μ t s) m)) - 1

private lemma defect_lim (hp : ∀ s : S, 0 < s.val.1) (t : ℝ) :
    Tendsto (fun m : ℕ => (m : ℝ) * ‖defect μ t m‖) atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℕ => (m : ℂ) * defect μ t m) atTop (𝓝 0) := by
    have hsum := tendsto_finsetSum (Finset.univ : Finset S) fun s _ =>
      (expansion (lin μ t s) (quad μ t s)).const_mul (wt μ s)
    rw [quadratic_zero μ hp t] at hsum
    apply hsum.congr
    intro m
    calc
      _ = (m : ℂ) * ((∑ s, wt μ s * Complex.exp (arg (lin μ t s) (quad μ t s) m))
          - (∑ s, wt μ s) - (scale m : ℂ) * ∑ s, wt μ s * lin μ t s) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro s _
        ring
      _ = _ := by rw [totalC, linear_zero μ hp, mul_zero, sub_zero]; rfl
  simpa only [norm_mul, Complex.norm_natCast, norm_zero] using h.norm

/- k 是当前剩余的水平距离，n 是还可读取的步数，m 是原始边界。 -/
private def phase (m : ℕ) (t y : ℝ) : ℂ :=
  Complex.exp (Complex.ofReal (t * y * scale m) * Complex.I)

private def cf (t : ℝ) (m n : ℕ) (k : ℤ) : ℂ :=
  ∑ p : Fin n → S, (∏ i, wt μ (p i)) *
    phase m t ((hitY n k p : ℝ) - k * drift μ)

private def step (t : ℝ) (m : ℕ) (f : S → ℂ) : ℂ :=
  ∑ s, wt μ s * Complex.exp ((scale m : ℂ) * lin μ t s) * f s

private lemma cf_stop (t : ℝ) (m n : ℕ) {k : ℤ} (hk : k ≤ 0) :
    cf μ t m n k = phase m t (-(k : ℝ) * drift μ) := by
  have hy (p : Fin n → S) : hitY n k p = 0 := by
    cases n <;> simp only [hitY, if_pos hk]
  simp only [cf, hy, Int.cast_zero, zero_sub, neg_mul, ← Finset.sum_mul,
    ← Fintype.prod_sum (fun (_ : Fin n) (s : S) => wt μ s), totalC,
    Finset.prod_const_one, one_mul]

private lemma cf_step (t : ℝ) (m n : ℕ) {k : ℤ} (hk : 0 < k) :
    cf μ t m (n+1) k =
      step μ t m (fun s => cf μ t m n (k - s.val.1)) := by
  unfold cf step
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => S)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ,
    hitY, if_neg hk.not_ge, Int.cast_add, Int.cast_sub]
  unfold phase
  rw [mul_mul_mul_comm (wt μ s) (Complex.exp _), ← Complex.exp_add]
  congr 2
  unfold lin
  push_cast
  ring

private lemma step_bound (t : ℝ) (m : ℕ) (f g : S → ℂ) {d : ℝ}
    (h : ∀ s, ‖f s - g s‖ ≤ d) : ‖step μ t m f - step μ t m g‖ ≤ d := by
  unfold step
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ s, (μ s).toReal * d := by
      apply Finset.sum_le_sum
      intro s _
      have e : ‖Complex.exp ((scale m : ℂ) * lin μ t s)‖ = 1 := by
        rw [lin, ← mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
      rw [← mul_sub, norm_mul, norm_mul, e, mul_one, wt, Complex.norm_real,
        Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact mul_le_mul_of_nonneg_left (h s) ENNReal.toReal_nonneg
    _ = d := by rw [← Finset.sum_mul, total, one_mul]

private lemma char_scaled (t : ℝ) (m : ℕ) (p : PMF (Fin m → S))
    (hw : ∀ v, p v = ∏ i, μ (v i)) :
    charFun (scaledLaw μ m p : Measure ℝ) t = cf μ t m m m := by
  change charFun (p.toMeasure.map (fun v => ((hitY m m v : ℝ) - m * drift μ) /
    Real.sqrt m)) t = _
  rw [charFun_apply_real]
  rw [integral_map (measurable_of_finite _).aemeasurable
    (Continuous.aestronglyMeasurable (by fun_prop)), PMF.integral_eq_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [hw, ENNReal.toReal_prod, Complex.real_smul, Complex.ofReal_prod]
  simp only [wt, phase, scale, Int.cast_natCast, div_eq_mul_inv, mul_assoc]
  push_cast
  ring_nf

/- 比较函数在正距离处模长至多为 1，代入递推后的误差恰好是它乘以 defect。 -/
private def model (t : ℝ) (m : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (Complex.ofReal (-(rate μ t) * scale m ^ 2 * k))

private lemma model_step (hp : ∀ s : S, 0 < s.val.1) (t : ℝ) (m : ℕ)
    {k : ℤ} (hk : 0 < k) :
    ‖step μ t m (fun s => model μ t m (k - s.val.1)) - model μ t m k‖ ≤
      ‖defect μ t m‖ := by
  have he : step μ t m (fun s => model μ t m (k - s.val.1)) - model μ t m k =
      defect μ t m * model μ t m k := by
    unfold step defect
    rw [sub_mul, one_mul, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    unfold model
    rw [mul_assoc, mul_assoc (wt μ s), ← Complex.exp_add, ← Complex.exp_add]
    congr 2
    unfold arg quad
    push_cast
    ring
  rw [he, norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  rw [model, Complex.norm_exp, Complex.ofReal_re, Real.exp_le_one_iff]
  have hv := var_nonneg μ hp
  unfold rate
  exact mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
    (by positivity)

private lemma model_target (hp : ∀ s : S, 0 < s.val.1) (t : ℝ) {m : ℕ} (hm : 0 < m) :
    model μ t m m = charFun (gaussianReal 0 (varianceRate μ).toNNReal) t := by
  rw [charFun_gaussianReal, model, Int.cast_natCast, mul_assoc,
    mul_comm (scale m ^ 2), scale_sq hm, mul_one, Real.coe_toNNReal _ (var_nonneg μ hp)]
  unfold rate
  push_cast
  ring_nf

/- 末步越过边界时，剩余距离属于有限区间 [-B,0]。 -/
private def edge (t : ℝ) (B : ℤ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc (-B) 0, ‖phase m t (-(k : ℝ) * drift μ) - model μ t m k‖

private lemma edge_lim (t : ℝ) (B : ℤ) :
    Tendsto (edge μ t B) atTop (𝓝 0) := by
  have h (k : ℤ) : Tendsto (fun m => ‖phase m t (-(k : ℝ) * drift μ) -
      model μ t m k‖) atTop (𝓝 0) := by
    have hcont : Continuous (fun x : ℝ =>
        ‖Complex.exp (Complex.ofReal (t * (-(k : ℝ) * drift μ) * x) * Complex.I) -
          Complex.exp (Complex.ofReal (-(rate μ t) * x ^ 2 * k))‖) := by fun_prop
    simpa [Function.comp_def, phase, model] using (hcont.tendsto 0).comp scale_lim
  unfold edge
  simpa using tendsto_finsetSum (Finset.Icc (-B) 0) (fun k _ => h k)

private lemma error_bound (hp : ∀ s : S, 0 < s.val.1) (t : ℝ) (m : ℕ)
    (B : ℤ) (hb : ∀ s : S, s.val.1 ≤ B) (n : ℕ) (k : ℤ)
    (hl : -B ≤ k) (hu : k ≤ (n : ℤ)) :
    ‖cf μ t m n k - model μ t m k‖ ≤ edge μ t B m + n * ‖defect μ t m‖ := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    by_cases hk : k ≤ 0
    · rw [cf_stop μ t m n hk]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      unfold edge
      exact Finset.single_le_sum
        (f := fun i : ℤ => ‖phase m t (-(i : ℝ) * drift μ) - model μ t m i‖)
        (fun _ _ => norm_nonneg _)
        (Finset.mem_Icc.mpr ⟨hl, hk⟩)
    have hk' : 0 < k := by omega
    cases n with
    | zero => omega
    | succ n =>
      rw [cf_step μ t m n hk']
      let g : S → ℂ := fun s => model μ t m (k - s.val.1)
      rw [← dist_eq_norm]
      refine (dist_triangle _ (step μ t m g) _).trans ?_
      rw [dist_eq_norm, dist_eq_norm]
      have hrec (s : S) : ‖cf μ t m n (k - s.val.1) - g s‖ ≤
          edge μ t B m + n * ‖defect μ t m‖ := by
        have hpos := hp s
        have hbound := hb s
        exact ih n (by omega) _ (by omega) (by omega)
      refine (add_le_add (step_bound μ t m _ g hrec) (model_step μ hp t m hk')).trans ?_
      rw [Nat.cast_succ, add_mul, one_mul, add_assoc]

private lemma cf_limit (hp : ∀ s : S, 0 < s.val.1) (t : ℝ) :
    Tendsto (fun m => cf μ t m m m) atTop
      (𝓝 (charFun (gaussianReal 0 (varianceRate μ).toNNReal) t)) := by
  let B : ℤ := ∑ s : S, s.val.1
  have hb (s : S) : s.val.1 ≤ B :=
    Finset.single_le_sum (f := fun s : S => s.val.1)
      (fun a _ => (hp a).le) (Finset.mem_univ s)
  have hB : 0 ≤ B := Finset.sum_nonneg (fun s _ => (hp s).le)
  have hlim := (edge_lim μ t B).add (defect_lim μ hp t)
  rw [zero_add] at hlim
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [← model_target μ hp t hm]
  exact error_bound μ hp t m B hb m m (by omega) le_rfl

end DirectedWalk

open DirectedWalk

theorem OMA.solution : type_of% @OMA.S_mo_100903_c2.main := by
  intro S μ hp
  let walk (m : ℕ) := PMF.ofFintype (fun p : Fin m → S => ∏ i, μ (p i)) (paths μ m)
  refine ⟨walk, fun _ _ => rfl, ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr ?_⟩
  intro t
  apply (cf_limit μ hp t).congr
  intro m
  exact (char_scaled μ t m (walk m) (fun _ => rfl)).symm

end

