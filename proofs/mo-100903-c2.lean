import OMAStatements.S_mo_100903_c2

/-!
对固定频率 t，按第一步分解中心化后的特征函数。记 m 为所求边界，
k 为剩余距离，将特征函数与 exp(-σ² t² k / (2m)) 比较。
由漂移与方差公式，单步递推误差的前两阶系数为零，故误差为 o(1/m)。
正水平增量保证最多累积 m 次误差，停止时只需处理有限个可能的越界量。
最后用 Lévy 连续性定理得到概率测度的弱收敛。
-/

noncomputable section
open OMA.S_mo_100903_c2 MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped Topology

namespace DirectedWalk

variable {S : Finset (ℤ × ℤ)} (μ : PMF S)

lemma total : ∑ s, (μ s).toReal = 1 := by
  simpa using (PMF.integral_eq_sum μ fun _ => (1 : ℝ)).symm

def wt (s : S) : ℂ := (μ s).toReal

lemma totalC : ∑ s, wt μ s = 1 := by
  unfold wt; exact_mod_cast total μ

lemma mean_pos (hp : ∀ s : S, 0 < s.val.1) : 0 < mean μ (fun s => s.val.1) :=
  one_pos.trans_le <| (total μ).symm.trans_le <| Finset.sum_le_sum fun s _ =>
    le_mul_of_one_le_right ENNReal.toReal_nonneg (Int.cast_one_le_of_pos (hp s))

lemma var_nonneg (hp : ∀ s : S, 0 < s.val.1) : 0 ≤ varianceRate μ :=
  div_nonneg (by unfold mean; positivity) (mean_pos μ hp).le

def scale (m : ℕ) : ℝ := (Real.sqrt m)⁻¹

lemma scale_lim : Tendsto scale atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

lemma scale_sq {m : ℕ} (hm : 0 < m) : (m : ℝ) * scale m ^ 2 = 1 := by
  simp [scale, hm.ne']

def arg (a b : ℂ) (m : ℕ) := (scale m : ℂ) * (a + (scale m : ℂ) * b)

/- 步长 h = 1/√m。对每一个可能的增量，先减去一阶项，再取二阶极限。 -/
lemma expansion (a b : ℂ) :
    Tendsto (fun m : ℕ => (m : ℂ) *
      (Complex.exp (arg a b m) - 1 - (scale m : ℂ) * a)) atTop (𝓝 (b + a^2 / 2)) := by
  have hh := scale_lim.ofReal
  have hu := (hh.mul_const b).const_add a
  have hz := hh.mul hu
  simp only [Complex.ofReal_zero, zero_mul, add_zero] at hu hz
  have he : ∀ᶠ m : ℕ in atTop, (m : ℂ) * (scale m : ℂ)^2 = 1 :=
    (eventually_gt_atTop 0).mono fun m hm => mod_cast scale_sq hm
  have hz2 : Tendsto (fun m : ℕ => (m : ℂ) * arg a b m ^ 2) atTop (𝓝 (a^2)) :=
    (hu.pow 2).congr' <| he.mono fun m hm => by simp only [arg, mul_pow, ← mul_assoc, hm, one_mul]
  have hl := ((((isBigO_refl (fun m : ℕ => (m : ℂ)) atTop).mul_isLittleO
    ((Complex.exp_sub_sum_range_succ_isLittleO_pow 2).comp_tendsto hz)).tendsto_zero_of_tendsto
    hz2).add_const b).add (hz2.div_const 2)
  rw [zero_add] at hl
  refine hl.congr' (he.mono fun m hm => ?_)
  simp [Finset.sum_range_succ, arg]
  linear_combination -b * hm

def rate (t : ℝ) := varianceRate μ * t ^ 2 / 2

def lin (t : ℝ) (s : S) : ℂ := ↑(t * ((s.val.2 : ℝ) - drift μ * s.val.1)) * Complex.I

def quad (t : ℝ) (s : S) : ℂ := ↑(rate μ t * (s.val.1 : ℝ))

lemma linear_zero (hp : ∀ s : S, 0 < s.val.1) (t : ℝ) : ∑ s, wt μ s * lin μ t s = 0 := by
  have h : ∑ s, (μ s).toReal * ((s.val.2 : ℝ) - drift μ * s.val.1) = 0 := by
    simp only [mul_sub, mul_left_comm _ (drift μ), Finset.sum_sub_distrib, ← Finset.mul_sum]
    exact sub_eq_zero.2 (div_mul_cancel₀ _ (mean_pos μ hp).ne').symm
  simp [Complex.ext_iff, wt, lin, mul_left_comm _ t, ← Finset.mul_sum, -Finset.univ_eq_attach, h]

lemma quadratic_zero (hp : ∀ s : S, 0 < s.val.1) (t : ℝ) :
    ∑ s, wt μ s * (quad μ t s + lin μ t s ^ 2 / 2) = 0 := by
  have h : varianceRate μ * mean μ (fun s => s.val.1) -
      mean μ (fun s => ((s.val.2 : ℝ) - drift μ * s.val.1) ^ 2) = 0 :=
    sub_eq_zero.2 (div_mul_cancel₀ _ (mean_pos μ hp).ne')
  have := congr(Complex.ofReal (t ^ 2 / 2 * $h))
  simp only [mean, Finset.mul_sum, ← Finset.sum_sub_distrib, Complex.ofReal_sum, mul_zero,
    Complex.ofReal_zero] at this
  refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) this
  simp only [wt, quad, rate, lin, mul_pow _ Complex.I, Complex.I_sq]
  push_cast; ring

def defect (t : ℝ) (m : ℕ) : ℂ :=
  (∑ s, wt μ s * Complex.exp (arg (lin μ t s) (quad μ t s) m)) - 1

lemma defect_lim (hp : ∀ s : S, 0 < s.val.1) (t : ℝ) :
    Tendsto (fun m : ℕ => (m : ℝ) * ‖defect μ t m‖) atTop (𝓝 0) := by
  have h : Tendsto (fun m : ℕ => (m : ℂ) * defect μ t m) atTop (𝓝 0) := by
    rw [← quadratic_zero μ hp t]
    refine (tendsto_finsetSum _ fun s _ =>
      (expansion (lin μ t s) (quad μ t s)).const_mul (wt μ s)).congr fun m => ?_
    simp only [mul_left_comm (wt μ _), ← Finset.mul_sum, mul_sub, mul_one, Finset.sum_sub_distrib,
      ← Finset.sum_mul, totalC, one_mul, linear_zero μ hp, mul_zero, sub_zero, defect]
  simpa using h.norm

/- k 是当前剩余的水平距离，n 是还可读取的步数，m 是原始边界。 -/
def phase (m : ℕ) (t y : ℝ) : ℂ := Complex.exp (Complex.ofReal (t * y * scale m) * Complex.I)

def cf (t : ℝ) (m n : ℕ) (k : ℤ) : ℂ :=
  ∑ p : Fin n → S, (∏ i, wt μ (p i)) * phase m t ((hitY n k p : ℝ) - k * drift μ)

def step (t : ℝ) (m : ℕ) (f : S → ℂ) : ℂ :=
  ∑ s, wt μ s * Complex.exp ((scale m : ℂ) * lin μ t s) * f s

lemma cf_stop (t : ℝ) (m n : ℕ) {k : ℤ} (hk : k ≤ 0) :
    cf μ t m n k = phase m t (-(k : ℝ) * drift μ) := by
  have hy (p : Fin n → S) : hitY n k p = 0 := by cases n <;> simp [hitY, hk]
  simp [cf, hy, ← Finset.sum_mul, ← Fintype.prod_sum fun (_ : Fin n) => wt μ, -Finset.univ_eq_attach, totalC]

lemma cf_step (t : ℝ) (m n : ℕ) {k : ℤ} (hk : 0 < k) :
    cf μ t m (n+1) k = step μ t m (fun s => cf μ t m n (k - s.val.1)) := by
  unfold cf step
  rw [← (Fin.consEquiv fun _ => S).sum_comp, Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun p _ => ?_
  simp only [Fin.prod_univ_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, hitY,
    if_neg hk.not_ge, phase, lin]
  rw [mul_mul_mul_comm (wt μ s) (Complex.exp _), ← Complex.exp_add]
  push_cast
  ring_nf

lemma step_bound (t : ℝ) (m : ℕ) (f g : S → ℂ) {d : ℝ} (h : ∀ s, ‖f s - g s‖ ≤ d) :
    ‖step μ t m f - step μ t m g‖ ≤ d := by
  unfold step
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le_of_le (n := fun s => (μ s).toReal * d) _ fun s _ => ?_).trans_eq
    (by rw [← Finset.sum_mul, total, one_mul])
  rw [← mul_sub, norm_mul, norm_mul]
  simp [wt, lin, Complex.norm_exp]
  gcongr
  exact h s

/- 比较函数在正距离处模长至多为 1，代入递推后的误差恰好是它乘以 defect。 -/
def model (t : ℝ) (m : ℕ) (k : ℤ) : ℂ :=
  Complex.exp (Complex.ofReal (-(rate μ t) * scale m ^ 2 * k))

lemma model_step (hp : ∀ s : S, 0 < s.val.1) (t : ℝ) (m : ℕ) {k : ℤ} (hk : 0 < k) :
    ‖step μ t m (fun s => model μ t m (k - s.val.1)) - model μ t m k‖ ≤ ‖defect μ t m‖ := by
  have he : step μ t m (fun s => model μ t m (k - s.val.1)) - model μ t m k =
      defect μ t m * model μ t m k := by
    unfold step defect
    rw [sub_mul, one_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [model, arg, quad, mul_assoc, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [he, norm_mul, model, Complex.norm_exp_ofReal]
  refine mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.2 ?_)
  have := var_nonneg μ hp
  have : (0:ℝ) ≤ k := mod_cast hk.le
  rw [neg_mul, neg_mul, neg_nonpos, rate]
  positivity

/- 末步越过边界时，剩余距离属于有限区间 [-B,0]。 -/
def edge (t : ℝ) (B : ℤ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc (-B) 0, ‖phase m t (-(k : ℝ) * drift μ) - model μ t m k‖

lemma edge_lim (t : ℝ) (B : ℤ) : Tendsto (edge μ t B) atTop (𝓝 0) := by
  have h (k : ℤ) := (((scale_lim.const_mul (t * (-(k : ℝ) * drift μ))).ofReal.mul_const
    Complex.I).cexp.sub
    (((scale_lim.pow 2).const_mul (-(rate μ t))).mul_const (k : ℝ)).ofReal.cexp).norm
  unfold edge
  simpa [phase, model] using tendsto_finsetSum (Finset.Icc (-B) 0) fun k _ => h k

lemma error_bound (hp : ∀ s : S, 0 < s.val.1) (t : ℝ) (m : ℕ)
    (B : ℤ) (hb : ∀ s : S, s.val.1 ≤ B) (n : ℕ) (k : ℤ) (hl : -B ≤ k) (hu : k ≤ (n : ℤ)) :
    ‖cf μ t m n k - model μ t m k‖ ≤ edge μ t B m + n * ‖defect μ t m‖ := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    rcases le_or_gt k 0 with hk | hk
    · rw [cf_stop μ t m n hk]
      exact le_add_of_le_of_nonneg (Finset.single_le_sum
        (f := fun i : ℤ => ‖phase m t (-(i : ℝ) * drift μ) - model μ t m i‖)
        (fun _ _ => norm_nonneg _) (Finset.mem_Icc.mpr ⟨hl, hk⟩)) (by positivity)
    cases n with
    | zero => omega
    | succ n =>
      rw [cf_step μ t m n hk]
      refine (norm_sub_le_norm_sub_add_norm_sub _
        (step μ t m fun s => model μ t m (k - s.val.1)) _).trans
        ((add_le_add (step_bound μ t m _ _ (d := edge μ t B m + n * ‖defect μ t m‖) fun s => ?_)
          (model_step μ hp t m hk)).trans_eq (by push_cast; ring))
      have := hp s
      have := hb s
      exact ih n (by omega) _ (by omega) (by omega)

lemma cf_limit (hp : ∀ s : S, 0 < s.val.1) (t : ℝ) :
    Tendsto (fun m => cf μ t m m m) atTop
      (𝓝 (charFun (gaussianReal 0 (varianceRate μ).toNNReal) t)) := by
  have hb (s : S) : s.val.1 ≤ ∑ s : S, s.val.1 :=
    Finset.single_le_sum (f := fun s : S => s.val.1) (fun a _ => (hp a).le) (Finset.mem_univ s)
  have hB : (0:ℤ) ≤ ∑ s : S, s.val.1 := Finset.sum_nonneg fun s _ => (hp s).le
  have hlim := (edge_lim μ t (∑ s : S, s.val.1)).add (defect_lim μ hp t)
  rw [zero_add] at hlim
  refine tendsto_iff_norm_sub_tendsto_zero.mpr <| squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_gt_atTop 0).mono fun m hm => ?_) hlim
  have h : charFun (gaussianReal 0 (varianceRate μ).toNNReal) t = model μ t m m := by
    rw [charFun_gaussianReal, model, mul_assoc (-rate μ t), Int.cast_natCast,
      mul_comm (scale m ^ 2), scale_sq hm]
    simp [rate, var_nonneg μ hp]
  rw [h]
  exact error_bound μ hp t m _ hb m m (by omega) le_rfl

end DirectedWalk

open DirectedWalk

theorem OMA.solution : type_of% @OMA.S_mo_100903_c2.main := by
  intro S μ hp
  refine ⟨fun m => PMF.ofFintype (fun p => ∏ i, μ (p i)) ?_, fun _ _ => rfl,
    ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr fun t =>
      (cf_limit μ hp t).congr fun m => ?_⟩
  · rw [← Fintype.prod_sum fun _ => μ]
    simp [(tsum_fintype _).symm.trans μ.tsum_coe, -Finset.univ_eq_attach]
  refine Eq.symm <| (charFun_apply_real ..).trans <|
    (integral_map (measurable_of_finite _).aemeasurable (by fun_prop)).trans <|
    (PMF.integral_eq_sum _ _).trans <| Finset.sum_congr rfl fun v _ => ?_
  simp [wt, phase, scale, div_eq_mul_inv]
  left
  ring_nf

end
