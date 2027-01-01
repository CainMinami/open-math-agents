import OMAStatements.S_mo_460604_c2

/-!
# 加权 Rademacher 反例

令独立公平符号乘以确定性权重 `w i`，则每条路径的平方和都等于总方差。
递推使得 `log (log (T n))` 最终至少为 `0.999 * L n`，并使权重的四次幂和
至少为 `T n ^ 2 / (3 * L n)`。后一估计保证矩母函数的对数在参数 `t n`
处比高斯上界至少小 `L n / 48`。因此即使阈值降至 `0.995 * t n * T n`，
越界概率仍可求和。Borel–Cantelli 引理给出几乎处处的严格上界。
-/

open MeasureTheory ProbabilityTheory Filter Real Finset OMA.S_mo_460604_c2
open scoped ENNReal
noncomputable section
namespace WeightedSigns

/- T n 是前 n+1 项的总方差。每个新权重的平方等于此前总方差除以 L n。 -/
def L (n : ℕ) : ℝ := log (n + 4 : ℝ)

def T : ℕ → ℝ
  | 0 => 4
  | n + 1 => T n * (1 + 1 / L n)

def w : ℕ → ℝ
  | 0 => 2
  | n + 1 => √(T n / L n)

lemma logFour : 1 < log 4 ∧ log 4 < 2 := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul (by norm_num) (by norm_num)]
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]

lemma Lmono : Monotone L := by
  intro i j hij
  unfold L
  exact log_le_log (by positivity) (by gcongr)

lemma Lone (n : ℕ) : 1 < L n := by
  exact lt_of_lt_of_le (by simpa [L] using logFour.1) (Lmono (Nat.zero_le n))

lemma Lpos (n : ℕ) : 0 < L n := lt_trans zero_lt_one (Lone n)

lemma Tpos (n : ℕ) : 0 < T n := by
  induction n with
  | zero => norm_num [T]
  | succ n ih =>
    rw [T]
    have := Lpos n
    positivity

lemma wSq (n : ℕ) : w (n+1) ^ 2 = T n / L n := by
  rw [w, sq_sqrt (div_nonneg (Tpos n).le (Lpos n).le)]

lemma Tstep (n : ℕ) : T (n+1) = T n + w (n+1) ^ 2 := by
  rw [T, wSq]
  ring

lemma sumSq (n : ℕ) : ∑ i ∈ range (n+1), w i ^ 2 = T n := by
  induction n with
  | zero => norm_num [w, T]
  | succ n ih => rw [sum_range_succ, ih, Tstep]

lemma logStep (n : ℕ) :
    log (T (n+1)) = log (T n) + log (1 + 1 / L n) := by
  have := Lpos n
  rw [T, log_mul (Tpos n).ne' (by positivity)]

lemma logGrowth (n : ℕ) :
    (n + 4 : ℝ) / (4 * L n) ≤ log (T n) ∧ log (T n) ≤ (n : ℝ) + 2 := by
  induction n with
  | zero =>
    norm_num [T, L]
    constructor
    · rw [div_le_iff₀ (by linarith [logFour.1] : 0 < 4 * log 4)]
      nlinarith [logFour.1]
    · exact logFour.2.le
  | succ n ih =>
    have hp := Lpos n
    have h1 := Lone n
    have h2 : 0 < 1 + 1 / L n := by positivity
    have hu : log (1 + 1 / L n) ≤ 1 := by
      have : 1 / L n ≤ 1 := (div_le_iff₀ hp).2 (by linarith)
      linarith [log_le_sub_one_of_pos h2]
    have hl : 1 / (4 * L n) ≤ log (1 + 1 / L n) := by
      have h := log_le_sub_one_of_pos (inv_pos.mpr h2)
      rw [log_inv] at h
      have he : (1 + 1 / L n)⁻¹ = L n / (L n + 1) := by
        rw [inv_eq_one_div]
        field_simp
      rw [he] at h
      refine le_trans ?_ (show 1 - L n / (L n + 1) ≤ _ by linarith)
      field_simp
      nlinarith
    rw [logStep, Nat.cast_succ]
    constructor
    · calc
        _ ≤ ((n : ℝ) + 1 + 4) / (4 * L n) := by
          gcongr
          exact Lmono (Nat.le_succ _)
        _ = (n + 4 : ℝ) / (4 * L n) + 1 / (4 * L n) := by ring
        _ ≤ _ := add_le_add ih.1 hl
    · linarith [ih.2]

lemma Ltop : Tendsto L atTop atTop := by
  apply tendsto_log_atTop.comp
  exact tendsto_atTop_mono (fun n : ℕ => show (n : ℝ) ≤ n + 4 by linarith)
    tendsto_natCast_atTop_atTop

lemma logLower : ∀ᶠ n in atTop, 0.999 * L n ≤ log (log (T n)) := by
  have ht : Tendsto (fun n => 4 * L n) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith [Lpos n] : ∀ n, L n ≤ 4 * L n) Ltop
  filter_upwards [ht.eventually (isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 0.00025))]
    with n hn
  have hp := Lpos n
  simp only [id_eq, Real.norm_eq_abs, abs_of_pos (show 0 < 4 * L n by positivity)] at hn
  have hl := log_le_log (by positivity) (logGrowth n).1
  rw [log_div (by positivity) (by positivity)] at hl
  change L n - log (4 * L n) ≤ _ at hl
  linarith [le_abs_self (log (4 * L n))]

lemma Ttop : Tendsto T atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ (show Tendsto (fun n => L n / 2) atTop atTop from
    Ltop.atTop_div_const (by norm_num : (0:ℝ) < 2))
  filter_upwards [logLower] with n hn
  have := Lpos n
  have hlog : 0 < log (T n) := lt_of_lt_of_le (by positivity) (logGrowth n).1
  linarith [log_le_sub_one_of_pos hlog, log_le_sub_one_of_pos (Tpos n)]

lemma logTgt (n : ℕ) : 1 < log (T n) := by
  induction n with
  | zero => exact logFour.1
  | succ n ih =>
    exact lt_of_lt_of_le ih (log_le_log (Tpos n) (by rw [Tstep]; exact le_add_of_nonneg_right (sq_nonneg _)))

lemma weightBound (n : ℕ) :
    |w n| ≤ √(T n) / √(log (log (T n))) := by
  have hp := log_pos (logTgt n)
  rw [← sqrt_div (Tpos n).le, ← Real.sqrt_sq_eq_abs, sqrt_le_sqrt_iff
    (div_nonneg (Tpos n).le hp.le), le_div_iff₀ hp]
  cases n with
  | zero =>
    have h : log (log 4) ≤ 1 := by
      linarith [log_le_sub_one_of_pos (show 0 < log 4 by linarith [logFour.1]), logFour.2]
    norm_num [w, T] at *
    linarith
  | succ n =>
    have hu : log (log (T (n+1))) ≤ L n := by
      apply log_le_log (by linarith [logTgt (n+1)])
      linarith [(logGrowth (n+1)).2, Nat.cast_succ (R := ℝ) n]
    calc
      _ ≤ w (n+1) ^ 2 * L n := mul_le_mul_of_nonneg_left hu (sq_nonneg _)
      _ = T n := by rw [wSq, div_mul_cancel₀ _ (Lpos n).ne']
      _ ≤ T (n+1) := by rw [Tstep]; exact le_add_of_nonneg_right (sq_nonneg _)

lemma Lstep (n : ℕ) : L (n+1) ≤ L n + 1 := by
  have h : 0 < (n : ℝ) + 4 := by positivity
  have h' : 0 < ((n : ℝ) + 1 + 4) / (n + 4) := by positivity
  have hi := log_le_sub_one_of_pos h'
  rw [log_div (by positivity) h.ne'] at hi
  have hj : ((n : ℝ) + 1 + 4) / (n + 4) ≤ 2 := by
    rw [div_le_iff₀ h]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  unfold L
  push_cast
  linarith

lemma maxWeight (n i : ℕ) (hi : i < n+1) : w i ^ 2 * L n ≤ 2 * T n := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    rw [this, w, T]
    have hl : L 0 < 2 := by simpa [L] using logFour.2
    linarith
  | succ n ih =>
    have hp := Lpos n
    have ht := Tpos n
    have h : w i ^ 2 * L n ≤ 2 * T n := by
      by_cases h : i < n+1
      · exact ih h
      · rw [show i = n+1 by omega, wSq, div_mul_cancel₀ _ hp.ne']
        linarith
    have h' : w i ^ 2 ≤ 2 * (T n / L n) := by
      rw [← mul_div_assoc, le_div_iff₀ hp]
      exact h
    rw [Tstep, wSq]
    nlinarith [mul_le_mul_of_nonneg_left (Lstep n) (sq_nonneg (w i))]

lemma fourth (n : ℕ) : T n ^ 2 ≤ 3 * L n * (∑ i ∈ range (n+1), w i ^ 4) := by
  induction n with
  | zero =>
    norm_num [w, T]
    linarith [Lone 0]
  | succ n ih =>
    have he : T n = w (n+1) ^ 2 * L n := by rw [wSq, div_mul_cancel₀ _ (Lpos n).ne']
    have hh : T (n+1)^2 ≤ T n ^ 2 + 3 * L n * w (n+1)^4 := by
      rw [Tstep, he]
      nlinarith [mul_le_mul_of_nonneg_right (Lone n).le (show 0 ≤ w (n+1)^4 by positivity)]
    rw [sum_range_succ]
    calc
      _ ≤ 3 * L n * ((∑ i ∈ range (n+1), w i ^ 4) + w (n+1)^4) := by linarith
      _ ≤ _ := by gcongr; exact Lmono (Nat.le_succ _)

/- 在 Chernoff 参数的取值范围内，由 cosh 的倍角公式保留四次修正项。 -/
lemma coshBound (x : ℝ) (hx : x ^ 2 ≤ 4) :
    cosh x ≤ exp (x ^ 2 / 2 - x ^ 4 / 64) := by
  have h₁ : cosh x ≤ 2 * exp (x^2 / 4) - 1 := by
    have h := cosh_le_exp_half_sq (x/2)
    have hs := pow_le_pow_left₀ (cosh_pos _).le h 2
    rw [← exp_nat_mul, show (↑(2 : ℕ) : ℝ) * ((x / 2) ^ 2 / 2) = x^2 / 4 by push_cast; ring] at hs
    have hd := cosh_two_mul (x/2)
    rw [show 2*(x/2) = x by ring] at hd
    linarith [cosh_sq_sub_sinh_sq (x/2)]
  have h₂ : x^2 / 8 * exp (x^2/4) ≤ exp (x^2/4) - 1 := by
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (x^2/4))
      (show 0 ≤ 2 - x^2/4 by linarith)
    nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)]
  have h₃ := pow_le_pow_left₀ (by positivity) h₂ 2
  have h₄ := mul_le_mul_of_nonneg_left (add_one_le_exp (-(x^4 / 64)))
    (sq_nonneg (exp (x^2/4)))
  rw [sub_eq_add_neg, exp_add, show exp (x^2 / 2) = exp (x^2/4) ^ 2 by
    rw [sq (exp _), ← exp_add]; congr 1; ring]
  nlinarith only [h₁, h₃, h₄]

abbrev Ω := ℕ → Bool
def coin : Measure Bool := bernoulliMeasure true false ⟨1/2, by constructor <;> norm_num⟩
instance : IsProbabilityMeasure coin := by unfold coin; infer_instance
def μ : Measure Ω := Measure.infinitePi (fun _ : ℕ => coin)
instance : IsProbabilityMeasure μ := by unfold μ; infer_instance

def signVal (i : ℕ) (b : Bool) : ℝ := if b then w i else -w i
def X (i : ℕ) (ω : Ω) : ℝ := signVal i (ω i)

lemma Xmeas (i : ℕ) : Measurable (X i) :=
  (measurable_of_countable (signVal i)).comp (measurable_pi_apply i)

lemma indep : iIndepFun X μ :=
  iIndepFun_infinitePi (P := fun _ : ℕ => coin) (X := signVal)
    (fun _ => measurable_of_countable _)

lemma coord (i : ℕ) : μ.map (fun ω => ω i) = coin :=
  Measure.infinitePi_map_eval (fun _ : ℕ => coin) i

lemma intCoord (i : ℕ) (f : Bool → ℝ) :
    Integrable (fun ω : Ω => f (ω i)) μ := by
  refine (integrable_map_measure (measurable_of_countable f).aestronglyMeasurable
    (measurable_pi_apply i).aemeasurable).mp ?_
  rw [coord]
  exact integrable_bernoulliMeasure _ _ _ _

lemma avgCoord (i : ℕ) (f : Bool → ℝ) :
    (∫ ω : Ω, f (ω i) ∂μ) = (f true + f false) / 2 := by
  rw [← integral_map (measurable_pi_apply i).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable, coord, coin, integral_bernoulliMeasure]
  simp only [smul_eq_mul]
  ring

lemma zeroMean (i : ℕ) : ∫ ω, X i ω ∂μ = 0 := by
  unfold X
  rw [avgCoord]
  simp [signVal]

lemma Xsq (i : ℕ) (ω : Ω) : X i ω ^ 2 = w i ^ 2 := by
  unfold X signVal
  split <;> simp

lemma sqInt (i : ℕ) : Integrable (fun ω => X i ω ^ 2) μ := by
  simp_rw [Xsq]
  exact integrable_const _

lemma V_eq (n : ℕ) (ω : Ω) : V X (n+1) ω = T n := by
  simp only [V, Xsq, sumSq]

lemma s2_eq (n : ℕ) : s2 μ X (n+1) = T n := by
  have hm : Measurable (S X (n+1)) := by
    unfold S
    rw [show (∑ k ∈ range (n+1), X k) = fun ω => ∑ k ∈ range (n+1), X k ω by ext; simp]
    exact Finset.measurable_sum _ (fun i _ => Xmeas i)
  have hz : ∫ ω, S X (n+1) ω ∂μ = 0 := by
    simp only [S, Finset.sum_apply]
    rw [integral_finsetSum (f := X) _ (fun i _ => intCoord i (signVal i))]
    simp only [zeroMean, sum_const_zero]
  unfold s2
  rw [← variance_of_integral_eq_zero hm.aemeasurable hz, S,
    IndepFun.variance_sum (fun i _ =>
      (memLp_two_iff_integrable_sq (Xmeas i).aestronglyMeasurable).mpr (sqInt i))
      (fun _ _ _ _ hij => indep.indepFun hij), ← sumSq]
  apply sum_congr rfl
  intro i _
  rw [variance_of_integral_eq_zero (Xmeas i).aemeasurable (zeroMean i)]
  simp [Xsq]

lemma mgfX (i : ℕ) (t : ℝ) : mgf (X i) μ t = cosh (t * w i) := by
  unfold mgf X
  rw [avgCoord i (fun b => exp (t * signVal i b))]
  simp [signVal, cosh_eq]

lemma allBounds (i : ℕ) : ∀ᵐ ω ∂μ, |X i ω| ≤ M μ X (i+1) := by
  refine ae_of_all _ (fun ω => ?_)
  rw [M, s2_eq, ← sqrt_sq_eq_abs, Xsq, sqrt_sq_eq_abs]
  exact weightBound i

lemma divergent : Tendsto (fun n => √(s2 μ X n)) atTop atTop := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simp only [s2_eq]
  exact tendsto_sqrt_atTop.comp Ttop

def t (n : ℕ) : ℝ := √(2 * L n / T n)

lemma tSq (n : ℕ) : t n ^ 2 = 2 * L n / T n := by
  have := Lpos n
  have := Tpos n
  exact sq_sqrt (by positivity)

lemma tScale (n : ℕ) : t n ^ 2 * T n = 2 * L n := by
  rw [tSq, div_mul_cancel₀ _ (Tpos n).ne']

lemma tBound (n i : ℕ) (hi : i ∈ range (n+1)) : (t n * w i)^2 ≤ 4 := by
  rw [mul_pow, tSq, div_mul_eq_mul_div, div_le_iff₀ (Tpos n)]
  linarith [maxWeight n i (mem_range.mp hi)]

lemma penalty (n : ℕ) : 4 * L n ≤ 3 * t n ^ 4 * (∑ i ∈ range (n+1), w i ^ 4) := by
  apply le_of_mul_le_mul_right _ (Lpos n)
  calc
    _ = t n ^ 4 * T n ^ 2 := by
      rw [show t n ^ 4 * T n ^ 2 = (t n ^ 2 * T n)^2 by ring, tScale]
      ring
    _ ≤ t n ^ 4 * (3 * L n * (∑ i ∈ range (n+1), w i ^ 4)) :=
      mul_le_mul_of_nonneg_left (fourth n) (by positivity)
    _ = _ := by ring

lemma mgfBound (n : ℕ) : mgf (S X (n+1)) μ (t n) ≤ exp (47 / 48 * L n) := by
  unfold S
  rw [indep.mgf_sum Xmeas]
  simp_rw [mgfX]
  calc
    _ ≤ ∏ i ∈ range (n+1), exp ((t n * w i)^2 / 2 - (t n * w i)^4 / 64) :=
      prod_le_prod (fun _ _ => (cosh_pos _).le)
        (fun i hi => coshBound _ (tBound n i hi))
    _ ≤ _ := by
      rw [← Real.exp_sum, exp_le_exp, sum_sub_distrib]
      simp_rw [mul_pow]
      rw [← Finset.sum_div, ← Finset.sum_div, ← Finset.mul_sum, ← Finset.mul_sum, sumSq, tScale]
      linarith [penalty n]

def bad (n : ℕ) : Set Ω := {ω | 0.995 * t n * T n ≤ S X (n+1) ω}

lemma probBound (n : ℕ) : μ.real (bad n) ≤ 1 / ((↑(n+4 : ℕ) : ℝ) ^ (1.01 : ℝ)) := by
  have hi : Integrable (fun ω => exp (t n * S X (n+1) ω)) μ :=
    indep.integrable_exp_mul_sum Xmeas
      (fun i _ => intCoord i (fun b => exp (t n * signVal i b)))
  have ht : 0 ≤ t n := sqrt_nonneg _
  calc
    _ ≤ exp (-(t n) * (0.995 * t n * T n)) * mgf (S X (n+1)) μ (t n) :=
      measure_ge_le_exp_mul_mgf _ ht hi
    _ ≤ exp (-(t n) * (0.995 * t n * T n)) * exp (47 / 48 * L n) :=
      mul_le_mul_of_nonneg_left (mgfBound n) (exp_pos _).le
    _ ≤ _ := by
      rw [← exp_add, Real.rpow_def_of_pos (by positivity), one_div, ← exp_neg, exp_le_exp]
      push_cast
      change _ ≤ -(L n * 1.01)
      linarith [tScale n, Lpos n]

lemma good : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ bad n := by
  have hs : Summable (fun n => μ.real (bad n)) := by
    have hp := (Real.summable_one_div_nat_rpow (p := 1.01)).mpr (by norm_num)
    exact Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) probBound
      ((summable_nat_add_iff 4).mpr hp)
  apply ae_eventually_notMem
  have he := ENNReal.ofReal_tsum_of_nonneg (fun _ => measureReal_nonneg) hs
  simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)] at he
  rw [← he]
  exact ENNReal.ofReal_ne_top

lemma ratioBound (n : ℕ) (ω : Ω) (hω : ω ∉ bad n)
    (hl : 0.999 * L n ≤ log (log (T n))) : R X (n+1) ω ≤ 0.999 := by
  have hp := Lpos n
  have hT := Tpos n
  have hlog := log_pos (logTgt n)
  have hd : 0 < 2 * T n * log (log (T n)) := by positivity
  rw [R, V_eq, div_le_iff₀ (sqrt_pos_of_pos hd)]
  refine (not_le.mp hω : S X (n+1) ω < 0.995 * t n * T n).le.trans ?_
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, mul_pow, sq_sqrt hd.le]
  have hscale := congrArg (fun x : ℝ => x * T n) (tScale n)
  linarith only [hscale, mul_le_mul_of_nonneg_left hl hT.le, mul_pos hp hT]

lemma upper : ∀ᵐ ω ∂μ, limsup (fun n => (R X n ω : EReal)) atTop ≤ ((0.999 : ℝ) : EReal) := by
  filter_upwards [good] with ω hω
  refine limsup_le_of_le (h := ?_)
  have hr : ∀ᶠ n in atTop, R X (n+1) ω ≤ 0.999 := by
    filter_upwards [hω, logLower] with n hn hl
    exact ratioBound n ω hn hl
  obtain ⟨N, hN⟩ := eventually_atTop.mp hr
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  cases n with
  | zero => omega
  | succ n => exact EReal.coe_le_coe_iff.mpr (hN n (by omega))

end WeightedSigns

open WeightedSigns

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460604_c2.main) := by
  intro h
  have h₁ := h Ω μ X Xmeas indep (fun i => ⟨intCoord i (signVal i), zeroMean i⟩)
    sqInt divergent allBounds
  obtain ⟨ω, hω, hu⟩ := (h₁.and upper).exists
  rw [hω] at hu
  have hl : ((0.999 : ℝ) : EReal) < 1 := by
    rw [← EReal.coe_one, EReal.coe_lt_coe_iff]
    norm_num
  exact (not_le.mpr hl) hu

end
