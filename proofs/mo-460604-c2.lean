import OMAStatements.S_mo_460604_c2

/-!
# 加权 Rademacher 反例

令独立公平符号乘以确定性权重 `w i`，则每条路径的平方和都等于总方差。
递推使得 `log (log (T n))` 最终至少为 `0.999 * L n`，并使权重的四次幂和
至少为 `T n ^ 2 / (3 * L n)`。后一估计保证矩母函数的对数在参数 `t n`
处比高斯上界至少小 `L n / 48`。因此即使阈值降至 `0.995 * t n * T n`，
越界概率仍可求和。Borel–Cantelli 引理给出几乎处处的严格上界。
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Real Finset OMA.S_mo_460604_c2
open scoped ENNReal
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
  rw [show (4 : ℝ) = 2 * 2 by norm_num, log_mul two_ne_zero two_ne_zero]
  constructor <;> linarith [log_two_gt_d9, log_two_lt_d9]

lemma Lmono : Monotone L := fun _ _ _ => log_le_log (by positivity) (by gcongr)

lemma Lone (n : ℕ) : 1 < L n := logFour.1.trans_le (log_le_log four_pos (by simp))

lemma Lpos (n : ℕ) : 0 < L n := one_pos.trans (Lone n)

lemma Tpos : ∀ n, 0 < T n
  | 0 => four_pos
  | n+1 => mul_pos (Tpos n) (by have := Lpos n; positivity)

lemma wSq (n : ℕ) : w (n+1) ^ 2 = T n / L n := sq_sqrt (div_nonneg (Tpos n).le (Lpos n).le)

lemma Tstep (n : ℕ) : T (n+1) = T n + w (n+1) ^ 2 := by
  rw [T, wSq]
  ring

lemma Tmono : Monotone T :=
  monotone_nat_of_le_succ fun n => (le_add_of_nonneg_right (sq_nonneg _)).trans_eq (Tstep n).symm

lemma sumSq (n : ℕ) : ∑ i ∈ range (n+1), w i ^ 2 = T n := by
  induction n with
  | zero => norm_num [w, T]
  | succ n ih => rw [sum_range_succ, ih, Tstep]

lemma logGrowth (n : ℕ) :
    (n + 4 : ℝ) / (4 * L n) ≤ log (T n) ∧ log (T n) ≤ (n : ℝ) + 2 := by
  induction n with
  | zero =>
    norm_num [T, L]
    refine ⟨?_, logFour.2.le⟩
    have := logFour.1
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  | succ n ih =>
    have hp := Lpos n
    have h1 := Lone n
    have h2 : 0 < 1 + 1 / L n := by positivity
    have hl : 1 / (4 * L n) ≤ log (1 + 1 / L n) := by
      refine le_trans ?_ (one_sub_inv_le_log_of_pos h2)
      rw [show 1 - (1 + 1 / L n)⁻¹ = 1 / (L n + 1) by field_simp; ring]
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    rw [T, log_mul (Tpos n).ne' h2.ne', Nat.cast_succ]
    refine ⟨le_trans ?_ (add_le_add ih.1 hl),
      by linarith [ih.2, log_le_sub_one_of_pos h2, (div_le_one hp).2 h1.le]⟩
    rw [← add_div, add_right_comm]
    gcongr
    exact Lmono n.le_succ

lemma Ltop : Tendsto L atTop atTop :=
  tendsto_log_atTop.comp (tendsto_atTop_add_const_right _ 4 tendsto_natCast_atTop_atTop)

lemma logLower : ∀ᶠ n in atTop, 0.999 * L n ≤ log (log (T n)) := by
  filter_upwards [(Ltop.const_mul_atTop four_pos).eventually
    (isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 0.00025))] with n hn
  have hp := Lpos n
  have h := (le_norm_self _).trans hn
  rw [id, norm_of_nonneg (by positivity)] at h
  have hl := log_le_log (by positivity) (logGrowth n).1
  rw [log_div (by positivity) (by positivity), ← L] at hl
  linarith

lemma logTgt (n : ℕ) : 1 < log (T n) :=
  logFour.1.trans_le (log_le_log four_pos (Tmono n.zero_le))

lemma Lstep (n : ℕ) : L (n+1) ≤ L n + 1 := by
  refine (log_le_log (y := 2 * (n+4 : ℝ)) (by positivity) (by norm_cast; omega)).trans ?_
  rw [log_mul two_ne_zero (by positivity), L]
  linarith [log_two_lt_d9]

lemma maxWeight (n i : ℕ) (hi : i < n+1) : w i ^ 2 * L n ≤ 2 * T n := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    rw [w, T]
    linarith [show L 0 < 2 by simpa [L] using logFour.2]
  | succ n ih =>
    have hp := Lpos n
    have h : w i ^ 2 * L n ≤ 2 * T n := by
      obtain h | rfl := Nat.lt_succ_iff_lt_or_eq.1 hi
      · exact ih h
      · rw [wSq, div_mul_cancel₀ _ hp.ne']
        linarith [Tpos n]
    rw [Tstep, wSq, mul_add 2, ← mul_div_assoc]
    linarith [mul_le_mul_of_nonneg_left (Lstep n) (sq_nonneg (w i)), (le_div_iff₀ hp).2 h]

lemma fourth (n : ℕ) : T n ^ 2 ≤ 3 * L n * (∑ i ∈ range (n+1), w i ^ 4) := by
  induction n with
  | zero =>
    norm_num [w, T]
    linarith [Lone 0]
  | succ n ih =>
    have hh : T (n+1)^2 ≤ T n ^ 2 + 3 * L n * w (n+1)^4 := by
      rw [Tstep, ← (eq_div_iff (Lpos n).ne').1 (wSq n)]
      nlinarith [mul_le_mul_of_nonneg_right (Lone n).le (show 0 ≤ w (n+1)^4 by positivity)]
    calc
      _ ≤ 3 * L n * ∑ i ∈ range (n+2), w i ^ 4 := by
        rw [sum_range_succ _ (n+1)]
        linarith
      _ ≤ _ := by gcongr; exact Lmono n.le_succ

/- 在 Chernoff 参数的取值范围内，由 cosh 的倍角公式保留四次修正项。 -/
lemma coshBound (x : ℝ) (hx : x ^ 2 ≤ 4) :
    cosh x ≤ exp (x ^ 2 / 2 - x ^ 4 / 64) := by
  have h₁ : cosh x ≤ 2 * exp (x^2 / 4) - 1 := by
    have hs : cosh (x/2) ^ 2 ≤ exp (x^2 / 4) :=
      (pow_le_pow_left₀ (cosh_pos _).le (cosh_le_exp_half_sq _) 2).trans_eq
        (by rw [← exp_nat_mul]; ring_nf)
    have hd := cosh_two_mul (x/2)
    rw [mul_div_cancel₀ x two_ne_zero, sinh_sq] at hd
    linarith
  have h₂ : x^2 / 8 * exp (x^2/4) ≤ exp (x^2/4) - 1 := by
    nlinarith [add_one_le_exp (x^2/4), mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx)]
  have h₃ := pow_le_pow_left₀ (by positivity) h₂ 2
  have h₄ := mul_le_mul_of_nonneg_left (add_one_le_exp (-(x^4 / 64)))
    (sq_nonneg (exp (x^2/4)))
  rw [show x^2/2 - x^4/64 = x^2/4 + x^2/4 + -(x^4/64) by ring, exp_add, exp_add]
  nlinarith only [h₁, h₃, h₄]

abbrev Ω := ℕ → Bool
abbrev coin : Measure Bool := bernoulliMeasure true false ⟨1/2, by norm_num⟩
abbrev μ : Measure Ω := Measure.infinitePi (fun _ : ℕ => coin)

def signVal (i : ℕ) (b : Bool) : ℝ := if b then w i else -w i
def X (i : ℕ) (ω : Ω) : ℝ := signVal i (ω i)

lemma Xmeas (i : ℕ) : Measurable (X i) :=
  Measurable.of_discrete.comp (measurable_pi_apply i)

lemma indep : iIndepFun X μ := iIndepFun_infinitePi fun _ => .of_discrete

lemma intCoord (i : ℕ) (f : Bool → ℝ) : Integrable (fun ω : Ω => f (ω i)) μ :=
  (measurePreserving_eval_infinitePi _ i).integrable_comp_of_integrable .of_finite

lemma avgCoord (i : ℕ) (f : Bool → ℝ) :
    (∫ ω : Ω, f (ω i) ∂μ) = (f true + f false) / 2 := by
  rw [← integral_map (measurable_pi_apply i).aemeasurable .of_discrete,
    Measure.infinitePi_map_eval, integral_bernoulliMeasure]
  norm_num
  ring

lemma zeroMean (i : ℕ) : ∫ ω, X i ω ∂μ = 0 :=
  (avgCoord i (signVal i)).trans (by simp [signVal])

lemma Xsq (i : ℕ) (ω : Ω) : X i ω ^ 2 = w i ^ 2 := by
  unfold X signVal
  split <;> simp

lemma s2_eq (n : ℕ) : s2 μ X (n+1) = T n := by
  have hz : ∫ ω, S X (n+1) ω ∂μ = 0 := by
    simp [S, integral_finsetSum (f := X) _ fun i _ => intCoord i (signVal i), zeroMean]
  rw [s2, S, ← variance_of_integral_eq_zero (aemeasurable_sum _ fun i _ => (Xmeas i).aemeasurable) hz,
    IndepFun.variance_sum (fun i _ =>
      (memLp_two_iff_integrable_sq (Xmeas i).aestronglyMeasurable).mpr (intCoord i (signVal i · ^ 2)))
      fun _ _ _ _ hij => indep.indepFun hij]
  simp [variance_of_integral_eq_zero (Xmeas _).aemeasurable (zeroMean _), Xsq, sumSq]

lemma mgfX (i : ℕ) (t : ℝ) : mgf (X i) μ t = cosh (t * w i) :=
  (avgCoord i fun b => exp (t * signVal i b)).trans (by simp [signVal, cosh_eq])

lemma allBounds (i : ℕ) : ∀ᵐ ω ∂μ, |X i ω| ≤ M μ X (i+1) := by
  refine ae_of_all _ fun ω => ?_
  rw [M, s2_eq, ← sqrt_div (Tpos i).le]
  apply abs_le_sqrt
  rw [Xsq, le_div_iff₀ (log_pos (logTgt i))]
  obtain - | n := i
  · norm_num [w, T]
    linarith [log_le_sub_one_of_pos (zero_lt_one.trans logFour.1), logFour.2]
  · refine (mul_le_mul_of_nonneg_left (?_ : _ ≤ L n) (sq_nonneg _)).trans
      (((eq_div_iff (Lpos n).ne').1 (wSq n)).trans_le (Tmono n.le_succ))
    apply log_le_log (by linarith [logTgt (n+1)])
    linarith [(logGrowth (n+1)).2, Nat.cast_succ (R := ℝ) n]

lemma divergent : Tendsto (fun n => √(s2 μ X n)) atTop atTop := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  simp only [s2_eq]
  exact tendsto_sqrt_atTop.comp (tendsto_atTop_mono
    (fun n => (log_le_self (zero_le_one.trans (logTgt n).le)).trans (log_le_self (Tpos n).le))
    (tendsto_atTop_mono' atTop logLower (Ltop.const_mul_atTop (by norm_num))))

def t (n : ℕ) : ℝ := √(2 * L n / T n)

lemma tScale (n : ℕ) : t n ^ 2 * T n = 2 * L n := by
  rw [t, sq_sqrt (div_nonneg (by linarith [Lpos n]) (Tpos n).le), div_mul_cancel₀ _ (Tpos n).ne']

lemma penalty (n : ℕ) : 4 * L n ≤ 3 * t n ^ 4 * (∑ i ∈ range (n+1), w i ^ 4) := by
  refine le_of_mul_le_mul_right ?_ (Lpos n)
  have h := mul_le_mul_of_nonneg_left (fourth n) (sq_nonneg (t n ^ 2))
  rw [← mul_pow, tScale] at h
  linarith

lemma mgfBound (n : ℕ) : mgf (S X (n+1)) μ (t n) ≤ exp (47 / 48 * L n) := by
  simp only [S, indep.mgf_sum Xmeas, mgfX]
  refine (prod_le_prod (fun _ _ => (cosh_pos _).le) fun i hi => coshBound _ ?_).trans ?_
  · refine le_of_mul_le_mul_right ?_ (Tpos n)
    rw [mul_pow, mul_right_comm, tScale]
    linarith [maxWeight n i (mem_range.mp hi)]
  simp only [← exp_sum, exp_le_exp, mul_pow, sum_sub_distrib, ← sum_div, ← mul_sum, sumSq, tScale]
  linarith [penalty n]

def bad (n : ℕ) : Set Ω := {ω | 0.995 * t n * T n ≤ S X (n+1) ω}

lemma probBound (n : ℕ) : μ.real (bad n) ≤ 1 / ((↑(n+4 : ℕ) : ℝ) ^ (1.01 : ℝ)) := by
  refine (measure_ge_le_exp_mul_mgf (t := t n) _ (sqrt_nonneg _) (indep.integrable_exp_mul_sum Xmeas
    fun i _ => intCoord i fun b => exp (t n * signVal i b))).trans
    ((mul_le_mul_of_nonneg_left (mgfBound n) (exp_pos _).le).trans ?_)
  rw [← exp_add, rpow_def_of_pos (by positivity), one_div, ← exp_neg, exp_le_exp]
  push_cast
  rw [← L]
  linarith [tScale n, Lpos n]

lemma good : ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, ω ∉ bad n := by
  have hs : Summable (fun n => μ.real (bad n)) :=
    Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) probBound
      ((summable_nat_add_iff 4).mpr (summable_one_div_nat_rpow.mpr (by norm_num)))
  apply ae_eventually_notMem
  simpa [ofReal_measureReal] using hs.tsum_ofReal_ne_top

end WeightedSigns

open WeightedSigns

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_460604_c2.main) := by
  intro h
  have h₁ := h Ω μ X Xmeas indep (fun i => ⟨intCoord i (signVal i), zeroMean i⟩)
    (fun i => intCoord i (signVal i · ^ 2)) divergent allBounds
  obtain ⟨ω, hω, hu⟩ := (h₁.and good).exists
  have h₂ : (1 : EReal) ≤ (0.999 : ℝ) := by
    rw [← hω, ← limsup_nat_add _ 1]
    refine limsup_le_of_le (h := ?_)
    filter_upwards [hu, logLower] with n hn hl
    apply EReal.coe_le_coe
    have hd := mul_pos (mul_pos two_pos (Tpos n)) (log_pos (logTgt n))
    simp only [R, V, Xsq, sumSq]
    rw [div_le_iff₀ (sqrt_pos_of_pos hd)]
    refine (not_le.mp hn).le.trans (le_of_sq_le_sq ?_ (by positivity))
    simp only [mul_pow, sq_sqrt hd.le]
    linarith only [congrArg (· * T n) (tScale n), mul_le_mul_of_nonneg_left hl (Tpos n).le,
      mul_pos (Lpos n) (Tpos n)]
  linarith [EReal.coe_le_coe_iff.1 h₂]

end
