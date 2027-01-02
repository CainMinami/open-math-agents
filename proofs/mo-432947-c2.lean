import OMAStatements.S_mo_432947_c2

open Real MeasureTheory Set Filter
open OMA.S_mo_432947_c2

namespace CentralFourth

/- 归一化后，c k 同时是 (1/2)ₖ / k! 和余弦的第 2k 阶矩。
   先用递推给出 c k ^ 4 ≤ 1 / (k + 1) ^ 2，以便在端点使用逐项积分。 -/
private noncomputable def c (k : ℕ) : ℝ := (k.centralBinom : ℝ) / 4 ^ k

private lemma c_zero : c 0 = 1 := by simp [c, Nat.centralBinom]

private lemma c_succ (k : ℕ) :
    c (k+1) = (2 * k + 1 : ℝ) / (2 * k + 2) * c k := by
  have h : ((k : ℝ) + 1) * (k+1).centralBinom = 2 * (2 * k + 1) * k.centralBinom := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ k
  unfold c
  rw [pow_succ]
  field_simp
  linear_combination 2 * h

private lemma poch (r : ℝ) (k : ℕ) :
    (ascPochhammer ℝ k).eval r = k.factorial * Ring.multichoose r k := by
  rw [← Polynomial.ascPochhammer_smeval_eq_eval,
    ← Ring.factorial_nsmul_multichoose_eq_ascPochhammer, nsmul_eq_mul]

private lemma half (k : ℕ) : Ring.multichoose (1/2 : ℝ) k = c k := by
  induction k with
  | zero => simp [c_zero]
  | succ k ih =>
    have h := poch (1/2) (k+1)
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, poch, ih, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_succ] at h
    rw [c_succ]
    apply mul_left_cancel₀ (show ((k : ℝ) + 1) * k.factorial ≠ 0 by positivity)
    rw [← h]
    field_simp
    ring

private lemma c_nonneg (k : ℕ) : 0 ≤ c k := by unfold c; positivity

private lemma c_bound (k : ℕ) : c k ^ 2 ≤ 1 / ((k : ℝ) + 1) := by
  induction k with
  | zero => simp [c_zero]
  | succ k ih =>
    rw [c_succ, mul_pow, Nat.cast_succ]
    refine (mul_le_mul_of_nonneg_left ih (sq_nonneg _)).trans ?_
    field_simp
    nlinarith

private lemma fourth : Summable (fun k : ℕ => c k ^ 4) := by
  have h := (Real.summable_one_div_nat_pow (p := 2) |>.mpr (by decide)).comp_injective
    (Nat.succ_injective)
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) h
  simp only [Function.comp_apply, Nat.cast_succ]
  simpa only [← pow_mul, div_pow, one_pow] using pow_le_pow_left₀ (sq_nonneg _) (c_bound k) 2

private lemma signed (r : ℝ) (k : ℕ) :
    Ring.choose (-r) k = (-1 : ℝ)^k * Ring.multichoose r k := by
  simp only [Ring.choose_neg', Units.smul_def, Int.coe_negOnePow_natCast, zsmul_eq_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one]

/- 对两个 -1/2 使用 Chu–Vandermonde 恒等式。消去符号后，
   生成函数平方的每个系数都是 1，因而平方就是几何级数。 -/
private lemma convolution (k : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, c p.1 * c p.2 = 1 := by
  have h := Ring.add_choose_eq k (Commute.all (-(1/2 : ℝ)) (-(1/2 : ℝ)))
  rw [show -(1/2 : ℝ) + -(1/2) = -1 by norm_num, signed, Ring.multichoose_one] at h
  apply mul_left_cancel₀ (pow_ne_zero k (show (-1 : ℝ) ≠ 0 by norm_num))
  rw [h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [signed, signed, half, half, ← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]
  ring

private lemma inside (m : ℕ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    Summable fun k : ℕ => c k ^ m * x ^ k := by
  have h := summable_geometric_of_lt_one hx.1 hx.2
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (c_nonneg k) _)
    (pow_nonneg hx.1 _)) (fun k => ?_) h
  have hc : c k ≤ 1 := by
    unfold c
    rw [div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast Nat.centralBinom_le_four_pow k
  exact mul_le_of_le_one_left (pow_nonneg hx.1 _) (pow_le_one₀ (c_nonneg k) hc)

private lemma binomial {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    HasSum (fun k : ℕ => c k ^ 1 * x ^ k) (√(1 - x))⁻¹ := by
  simp only [pow_one]
  have hs := inside 1 hx
  simp only [pow_one] at hs
  have hsq : (∑' k, c k * x ^ k) ^ 2 = (1 - x)⁻¹ := by
    rw [sq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs.norm hs.norm,
      ← (hasSum_geometric_of_lt_one hx.1 hx.2).tsum_eq]
    refine tsum_congr fun k => ?_
    conv_rhs => rw [← one_mul (x ^ k), ← convolution k, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp hp, pow_add]
    ring
  rw [← Real.sqrt_inv, ← hsq, Real.sqrt_sq (tsum_nonneg fun k =>
    mul_nonneg (c_nonneg k) (pow_nonneg hx.1 _))]
  exact hs.hasSum

private lemma moment (k : ℕ) :
    (∫ t in 0..π / 2, cos t ^ (2 * k)) = π / 2 * c k := by
  induction k with
  | zero => simp [c_zero]
  | succ k ih =>
    rw [Nat.mul_succ, integral_cos_pow, ih, c_succ]
    simp only [cos_pi_div_two, zero_pow (Nat.succ_ne_zero _), sin_zero, zero_mul, mul_zero,
      sub_zero, zero_div, zero_add, Nat.cast_mul, Nat.cast_ofNat]
    ring

private noncomputable def avg (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (2 / π) * ∫ t in 0..π / 2, f (x * cos t ^ 2)

/- 每次取平均都给第 k 项再乘一个 c k。积分区间取 Ioc，故即使 x = 1，
   代入幂级数的参数 x * cos t ^ 2 也严格小于 1。
   由非负性，hs 正好给出了逐项积分所需的范数积分可求和性。 -/
private lemma step {m : ℕ} {f : ℝ → ℝ}
    (hf : ∀ y ∈ Ico (0 : ℝ) 1, HasSum (fun k : ℕ => c k ^ m * y ^ k) (f y))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hs : Summable fun k : ℕ => c k ^ (m + 1) * x ^ k) :
    HasSum (fun k : ℕ => c k ^ (m + 1) * x ^ k) (avg f x) := by
  let F (k : ℕ) (t : ℝ) := 2 / π * (c k ^ m * (x * cos t ^ 2) ^ k)
  have hπ : 0 ≤ π / 2 := by positivity
  have hint (k : ℕ) : IntegrableOn (F k) (Ioc 0 (π/2)) := by
    have hc : Continuous (F k) := by unfold F; fun_prop
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hval (k : ℕ) :
      (∫ t in Ioc 0 (π/2), F k t) = c k ^ (m + 1) * x ^ k := by
    rw [← intervalIntegral.integral_of_le hπ]
    have hF : F k = fun t => (2 / π * (c k ^ m * x ^ k)) * cos t ^ (2 * k) := by
      ext t
      unfold F
      rw [mul_pow, pow_mul]
      ring
    rw [hF, intervalIntegral.integral_const_mul, moment, pow_succ]
    field_simp
  have hn : Summable fun k => ∫ t in Ioc 0 (π/2), ‖F k t‖ := by
    refine hs.congr fun k => ?_
    rw [← hval k]
    refine integral_congr_ae (Eventually.of_forall fun t => ?_)
    have hx0 := hx.1
    have hc := c_nonneg k
    exact (Real.norm_of_nonneg (show 0 ≤ F k t by unfold F; positivity)).symm
  have h := hasSum_integral_of_summable_integral_norm hint hn
  simp_rw [hval] at h
  suffices he : (∫ t in Ioc 0 (π/2), ∑' k, F k t) = avg f x by
    rwa [← he]
  unfold avg
  rw [← intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hπ]
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  have ht0 : 0 ≤ cos t := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [ht.1], ht.2⟩
  have ht1 : cos t < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi_div_two le_rfl ht.2 ht.1
  have hy : x * cos t ^ 2 ∈ Ico (0 : ℝ) 1 :=
    ⟨mul_nonneg hx.1 (sq_nonneg _),
      (mul_le_of_le_one_left (sq_nonneg _) hx.2).trans_lt (by nlinarith)⟩
  exact ((hf _ hy).mul_left (2 / π)).tsum_eq

private noncomputable def kernel (x : ℝ) : ℝ := (√(1 - x))⁻¹

private lemma integral_value :
    HasSum (fun k => c k ^ 4) (avg (avg (avg kernel)) 1) := by
  have h₂ (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) :
      HasSum (fun k => c k ^ 2 * x ^ k) (avg kernel x) :=
    step (m := 1) (fun _ hy => binomial hy) ⟨hx.1, hx.2.le⟩ (inside 2 hx)
  have h₃ (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) :
      HasSum (fun k => c k ^ 3 * x ^ k) (avg (avg kernel) x) :=
    step (m := 2) h₂ ⟨hx.1, hx.2.le⟩ (inside 3 hx)
  simpa only [one_pow, mul_one] using
    (step (m := 3) h₃ (x := 1) ⟨zero_le_one, le_rfl⟩ (by simpa using fourth))

private lemma hyper_value :
    hypergeometric [1/2, 1/2, 1/2, 1/2] [1, 1, 1] 1 = ∑' k, c k ^ 4 := by
  unfold hypergeometric
  refine tsum_congr fun k => ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, poch, half,
    Ring.multichoose_one, mul_one, one_pow]
  have hp : (k.factorial : ℝ) ≠ 0 := by positivity
  field_simp

end CentralFourth

open CentralFourth

theorem OMA.solution : type_of% @OMA.S_mo_432947_c2.main := by
  rw [hyper_value]
  constructor
  · have h : (fun k : ℕ => (Nat.choose (2 * k) k : ℝ) ^ 4 / 256 ^ k) =
        fun k => c k ^ 4 := by
      funext k
      unfold c Nat.centralBinom
      rw [div_pow, ← pow_mul, mul_comm k, pow_mul]
      norm_num
    rw [h]
    exact fourth.hasSum
  · rw [integral_value.tsum_eq]
    simp only [avg, kernel, one_mul, intervalIntegral.integral_const_mul]
    ring
