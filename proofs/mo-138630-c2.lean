import OMAStatements.S_mo_138630_c2

open Real MeasureTheory Set Polynomial Filter
open scoped Topology
noncomputable section
namespace OMA.S_mo_138630_c2

private lemma cp : 0 < c := by unfold c; positivity

private lemma phip (x : ℝ) : 0 < φ x := mul_pos cp (exp_pos _)

private lemma phiInt : Integrable φ :=
  (integrable_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul c

private lemma phiCont : Continuous φ := by unfold φ; fun_prop

private lemma total (x : ℝ) : Φ x + (∫ t in Ioi x, φ t) = 1 := by
  unfold Φ
  rw [intervalIntegral.integral_Iic_add_Ioi phiInt.integrableOn phiInt.integrableOn]
  unfold φ c
  rw [integral_const_mul, integral_gaussian, show π / (1 / 2) = 2 * π by ring,
    inv_mul_cancel₀ (by positivity)]

private lemma cdfMono : Monotone Φ := by
  intro x y h
  exact setIntegral_mono_set phiInt.integrableOn
    (Eventually.of_forall fun t => (phip t).le) (Eventually.of_forall fun _ ht => ht.trans h)

-- Integrating over a unit interval on the left suffices even in the far tail.
private lemma lower (x : ℝ) : c * exp (-(3 / 4) * x ^ 2 - 2) ≤ Φ x := by
  let k := c * exp (-(3 / 4) * x ^ 2 - 2)
  have h : x - 1 ≤ x := by linarith
  calc
    k = ∫ _t in x-1..x, k := by rw [intervalIntegral.integral_const]; simp
    _ ≤ ∫ t in x-1..x, φ t := by
      apply intervalIntegral.integral_mono_on h (intervalIntegrable_const)
        (phiCont.intervalIntegrable _ _)
      intro t ht
      apply mul_le_mul_of_nonneg_left _ cp.le
      apply Real.exp_le_exp.mpr
      have hsq : (t - x)^2 ≤ 1 := by
        nlinarith [ht.1, ht.2, mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)]
      nlinarith [sq_nonneg (3 * x - 2 * t)]
    _ ≤ Φ x := by
      rw [intervalIntegral.integral_of_le h]
      exact setIntegral_mono_set phiInt.integrableOn
        (Eventually.of_forall fun t => (phip t).le) (Eventually.of_forall fun _ ht => ht.2)

private lemma cdfp (x : ℝ) : 0 < Φ x := (mul_pos cp (exp_pos _)).trans_le (lower x)

private def target (x : ℝ) := φ x ^ 2 / Φ x
private def env (x : ℝ) := c * exp 4 * exp (-(1 / 8) * x ^ 2)

private lemma targetPos (x : ℝ) : 0 < target x :=
  div_pos (pow_pos (phip x) _) (cdfp x)

private lemma envInt : Integrable env :=
  (integrable_exp_neg_mul_sq (b := 1 / 8) (by norm_num)).const_mul _

private lemma envBound (x w : ℝ) (hw : |w| ≤ exp |x|) :
    |w| * target x ≤ env x := by
  unfold target
  rw [← mul_div_assoc, div_le_iff₀ (cdfp x)]
  have hc := cp
  have he : 0 ≤ env x := by unfold env; positivity
  refine (mul_le_mul_of_nonneg_right hw (sq_nonneg (φ x))).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (lower x) he)
  calc
    exp |x| * φ x ^ 2 = c ^ 2 * exp (|x| + (-(1/2) * x^2 + -(1/2) * x^2)) := by
      unfold φ
      rw [exp_add, exp_add]; ring
    _ ≤ c ^ 2 * exp (4 + -(1/8) * x^2 + (-(3/4) * x^2 - 2)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg c)
      apply Real.exp_le_exp.mpr
      nlinarith [sq_nonneg (|x| - 4), sq_abs x]
    _ = env x * (c * exp (-(3/4) * x^2 - 2)) := by
      unfold env
      rw [exp_add, exp_add]; ring

private lemma weightedInt (p : ℝ[X]) (hw : ∀ x : ℝ, |p.eval x| ≤ exp |x|) :
    Integrable (fun x => p.eval x * target x) := by
  have hm : Measurable target :=
    (phiCont.measurable.pow_const 2).div cdfMono.measurable
  apply envInt.mono' ((p.continuous.measurable.mul hm).aestronglyMeasurable)
  exact Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul, abs_of_pos (targetPos x)]
    exact envBound x _ (hw x)

-- Coefficient arithmetic for definite integrals.
private lemma prim_eq (p : ℝ[X]) (a b : ℝ) :
    (prim p).eval b - (prim p).eval a = ∫ x in a..b, p.eval x := by
  have hex : (fun x : ℝ => p.eval x) =
      fun x => ∑ i ∈ p.support, p.coeff i * x ^ i :=
    funext fun _ => Polynomial.eval_eq_sum
  rw [hex, intervalIntegral.integral_finsetSum
    (f := fun i x => p.coeff i * x ^ i)
    (fun i _ => (by fun_prop : Continuous (fun x : ℝ => p.coeff i * x ^ i)).intervalIntegrable _ _)]
  simp only [prim, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
  ring

private def cut (n : ℕ) (p : ℝ[X]) : ℝ → ℝ :=
  (Ioc (-radius n) (radius n)).indicator (fun x => p.eval x)

private lemma cutInt (n : ℕ) (p : ℝ[X]) : Integrable (cut n p) := by
  rw [cut, integrable_indicator_iff measurableSet_Ioc]
  exact (p.continuous.intervalIntegrable _ _).1

private lemma rad (n : ℕ) : -radius n ≤ radius n :=
  neg_le_self (Real.sqrt_nonneg _)

private lemma area_eq (n : ℕ) (p : ℝ[X]) : area n p = ∫ x, cut n p x := by
  rw [area, prim_eq, intervalIntegral.integral_of_le (rad n), cut, integral_indicator measurableSet_Ioc]

private lemma inside (x : ℝ) :
    ∀ᶠ n : ℕ in atTop, x ∈ Ioc (-radius n) (radius n) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (x ^ 2))] with n hn
  have h : |x| < radius n := by
    apply Real.lt_sqrt_of_sq_lt
    rw [sq_abs]
    change x ^ 2 < (n : ℝ) at hn
    linarith [sq_nonneg x]
  exact ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩

private lemma binEval (n : ℕ) (a x : ℝ) :
    (binomExp n a).eval x = (1 + a * x ^ 2 / (n : ℝ)) ^ n := by
  simp only [binomExp, eval_pow, eval_add, eval_one, eval_mul, eval_C, eval_X]
  ring

private lemma binLim (x a : ℝ) :
    Tendsto (fun n => (binomExp n a).eval x) atTop (𝓝 (exp (a * x ^ 2))) := by
  simp only [binEval]
  exact Real.tendsto_one_add_div_pow_exp _

private lemma binBounds {n : ℕ} {x : ℝ} (hx : x ∈ Ioc (-radius n) (radius n))
    (a : ℝ) (ha : -(1/2) ≤ a) :
    0 ≤ (binomExp n a).eval x ∧ (binomExp n a).eval x ≤ exp (a * x ^ 2) := by
  have hn : 0 < (n : ℝ) := by
    have h : 0 < radius n := by linarith [hx.1, hx.2]
    unfold radius at h
    linarith [Real.sqrt_pos.mp h]
  have hx2 : x ^ 2 ≤ 2 * (n : ℝ) :=
    (Real.sq_le (by positivity)).mpr ⟨hx.1.le, hx.2⟩
  rw [binEval]
  have hb : 0 ≤ 1 + a * x ^ 2 / (n : ℝ) := by
    rw [add_comm, ← neg_le_iff_add_nonneg, le_div_iff₀ hn]
    nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg x)]
  refine ⟨pow_nonneg hb _, ?_⟩
  calc
    _ ≤ exp (a * x ^ 2 / (n : ℝ)) ^ n := by
      apply pow_le_pow_left₀ hb _ n
      rw [add_comm]
      exact Real.add_one_le_exp _
    _ = exp (a * x ^ 2) := by
      rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn.ne']

private lemma densBounds (n : ℕ) (x : ℝ) :
    0 ≤ cut n (density n) x ∧ cut n (density n) x ≤ φ x := by
  unfold cut
  by_cases hx : x ∈ Ioc (-radius n) (radius n)
  · rw [indicator_of_mem hx, density, eval_mul, eval_C]
    obtain ⟨h, h'⟩ := binBounds hx (-(1/2)) le_rfl
    exact ⟨mul_nonneg cp.le h, mul_le_mul_of_nonneg_left h' cp.le⟩
  · rw [indicator_of_notMem hx]
    exact ⟨le_rfl, (phip x).le⟩

private lemma densLim (x : ℝ) :
    Tendsto (fun n => cut n (density n) x) atTop (𝓝 (φ x)) := by
  apply ((binLim x (-(1/2))).const_mul c).congr'
  filter_upwards [inside x] with n hn
  rw [cut, indicator_of_mem hn, density, eval_mul, eval_C]

private lemma massLim (s : Set ℝ) :
    Tendsto (fun n => ∫ t in s, cut n (density n) t) atTop (𝓝 (∫ t in s, φ t)) := by
  apply tendsto_integral_of_dominated_convergence φ
    (fun n => (cutInt n (density n)).integrableOn.aestronglyMeasurable) phiInt.integrableOn
  · exact fun n => Eventually.of_forall fun t => by
      rw [Real.norm_eq_abs, abs_of_nonneg (densBounds n t).1]
      exact (densBounds n t).2
  · exact Eventually.of_forall densLim

private lemma massBounds (n : ℕ) (s : Set ℝ) :
    0 ≤ (∫ t in s, cut n (density n) t) ∧
    (∫ t in s, cut n (density n) t) ≤ ∫ t in s, φ t :=
  ⟨integral_nonneg (fun t => (densBounds n t).1),
    integral_mono (cutInt n _).integrableOn phiInt.integrableOn (fun t => (densBounds n t).2)⟩

private lemma leftEq {n : ℕ} {x : ℝ} (hx : x ∈ Ioc (-radius n) (radius n)) :
    (leftMass n).eval x = ∫ t in Iic x, cut n (density n) t := by
  rw [leftMass, eval_sub, eval_C, prim_eq, intervalIntegral.integral_of_le hx.1.le,
    cut, setIntegral_indicator measurableSet_Ioc]
  have h : Iic x ∩ Ioc (-radius n) (radius n) = Ioc (-radius n) x := by
    ext t
    simp only [mem_inter_iff, mem_Iic, mem_Ioc]
    exact ⟨fun ht => ⟨ht.2.1, ht.1⟩, fun ht => ⟨ht.2, ht.1, ht.2.trans hx.2⟩⟩
  rw [h]

private lemma rightEq {n : ℕ} {x : ℝ} (hx : x ∈ Ioc (-radius n) (radius n)) :
    (rightMass n).eval x = ∫ t in Ioi x, cut n (density n) t := by
  rw [rightMass, eval_sub, eval_C, prim_eq, intervalIntegral.integral_of_le hx.2,
    cut, setIntegral_indicator measurableSet_Ioc]
  have h : Ioi x ∩ Ioc (-radius n) (radius n) = Ioc x (radius n) := by
    ext t
    simp only [mem_inter_iff, mem_Ioi, mem_Ioc]
    exact ⟨fun ht => ⟨ht.1, ht.2.2⟩, fun ht => ⟨ht.1, hx.1.trans ht.1, ht.2⟩⟩
  rw [h]

private lemma geomBounds {x y : ℝ} (hy : 0 ≤ y) (h : x + y ≤ 1)
    (n : ℕ) : 0 ≤ (∑ i ∈ Finset.range n, y ^ i) ∧
      (∑ i ∈ Finset.range n, y ^ i) * x ≤ 1 := by
  have hs : 0 ≤ ∑ i ∈ Finset.range n, y ^ i := by positivity
  refine ⟨hs, (mul_le_mul_of_nonneg_left (show x ≤ 1-y by linarith) hs).trans ?_⟩
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hy _)

private lemma recipBounds {n : ℕ} {x : ℝ} (hx : x ∈ Ioc (-radius n) (radius n)) :
    0 ≤ (reciprocal n).eval x ∧ (reciprocal n).eval x * Φ x ≤ 1 := by
  simp only [reciprocal, eval_finsetSum, eval_pow, rightEq hx]
  exact geomBounds (massBounds n (Ioi x)).1
    ((add_le_add_right (massBounds n (Ioi x)).2 _).trans_eq (total x)) n

private lemma recipLim (x : ℝ) :
    Tendsto (fun n => (reciprocal n).eval x) atTop (𝓝 (1 / Φ x)) := by
  let y (n : ℕ) := ∫ t in Ioi x, cut n (density n) t
  let Y := ∫ t in Ioi x, φ t
  have hy (n : ℕ) : 0 ≤ y n ∧ y n ≤ Y := massBounds n (Ioi x)
  have hY : Y < 1 := by
    change (∫ t in Ioi x, φ t) < 1
    linarith [total x, cdfp x]
  have hp : Tendsto (fun n => y n ^ n) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (tendsto_pow_atTop_nhds_zero_of_lt_one ((hy 0).1.trans (hy 0).2) hY)
      (fun n => pow_nonneg (hy n).1 n) (fun n => pow_le_pow_left₀ (hy n).1 (hy n).2 n)
  have hd : Tendsto (fun n => 1 - y n) atTop (𝓝 (Φ x)) := by
    rw [show Φ x = 1 - Y from eq_sub_of_add_eq (total x)]
    exact tendsto_const_nhds.sub (massLim _)
  have h := (hp.const_sub 1).div hd (cdfp x).ne'
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards [inside x] with n hn
  have hne : 0 < 1 - y n := sub_pos.mpr ((hy n).2.trans_lt hY)
  simp only [reciprocal, eval_finsetSum, eval_pow, rightEq hn]
  exact (div_eq_iff hne.ne').mpr (geom_sum_mul_neg (y n) n).symm

-- The positive exponential polynomial supplies a lower bound on 1/φ
-- after dividing by c. This lets the error certificate use only polynomials.
private lemma qBound {n : ℕ} {x : ℝ} (hx : x ∈ Ioc (-radius n) (radius n)) :
    ((binomExp n (-(1/2))).eval x * (binomExp n (1/2)).eval x * φ x) ^ 2 ≤
      (density n).eval x ^ 2 := by
  have hb := (binBounds hx (-(1/2)) le_rfl).1
  obtain ⟨hp,hp'⟩ := binBounds hx (1/2) (by norm_num)
  apply pow_le_pow_left₀ (mul_nonneg (mul_nonneg hb hp) (phip x).le) _ 2
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp' hb) (phip x).le).trans ?_
  rw [density, eval_mul, eval_C, φ, neg_mul, Real.exp_neg]
  exact le_of_eq (by field_simp)

private lemma approxLe (n : ℕ) (x : ℝ) :
    cut n (approx n) x ≤ target x := by
  unfold cut
  by_cases hx : x ∈ Ioc (-radius n) (radius n)
  · have hb := densBounds n x
    rw [cut, indicator_of_mem hx] at hb
    rw [indicator_of_mem hx, approx, eval_mul, eval_pow, target, le_div_iff₀ (cdfp x),
      mul_assoc]
    exact (mul_le_of_le_one_right (sq_nonneg _) (recipBounds hx).2).trans
      (pow_le_pow_left₀ hb.1 hb.2 _)
  · rw [indicator_of_notMem hx]
    exact (targetPos x).le

private lemma captureBounds (n : ℕ) (x : ℝ) :
    0 ≤ cut n (captured n) x ∧
    cut n (captured n) x * target x ≤ env x * cut n (approx n) x := by
  unfold cut
  by_cases hx : x ∈ Ioc (-radius n) (radius n)
  · rw [indicator_of_mem hx, indicator_of_mem hx]
    obtain ⟨hs, _⟩ := recipBounds hx
    have hl : 0 ≤ (leftMass n).eval x ∧ (leftMass n).eval x ≤ Φ x := by
      rw [leftEq hx]
      exact massBounds n _
    obtain ⟨he, he'⟩ := binBounds hx (-(1/8)) (by norm_num)
    have hc := cp
    have he0 : 0 ≤ c * exp 4 := by positivity
    have hl0 := hl.1
    simp only [captured, approx, eval_mul, eval_pow, eval_C]
    refine ⟨by positivity, ?_⟩
    rw [target, ← mul_div_assoc, div_le_iff₀ (cdfp x)]
    let q := (binomExp n (-(1/2))).eval x * (binomExp n (1/2)).eval x
    let e := c * exp 4 * (binomExp n (-(1/8))).eval x
    have he₁ : e ≤ env x := mul_le_mul_of_nonneg_left he' he0
    have he₂ : 0 ≤ env x := (mul_nonneg he0 he).trans he₁
    calc
      _ = e * (q * φ x) ^ 2 * (leftMass n).eval x * (reciprocal n).eval x := by
        dsimp only [e, q]
        ring
      _ ≤ env x * (density n).eval x ^ 2 * Φ x * (reciprocal n).eval x :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul (mul_le_mul he₁ (qBound hx) (sq_nonneg _) he₂) hl.2 hl.1
            (mul_nonneg he₂ (sq_nonneg _))) hs
      _ = _ := by ring
  · rw [indicator_of_notMem hx, indicator_of_notMem hx]
    simp

private lemma capturedLe (n : ℕ) (x : ℝ) : cut n (captured n) x ≤ env x := by
  have he : 0 ≤ env x := mul_nonneg (mul_nonneg cp.le (exp_pos _).le) (exp_pos _).le
  exact le_of_mul_le_mul_right
    ((captureBounds n x).2.trans (mul_le_mul_of_nonneg_left (approxLe n x) he)) (targetPos x)

private lemma pointError (n : ℕ) (x w : ℝ) (hw : |w| ≤ exp |x|) :
    |w * target x - w * cut n (approx n) x| ≤ env x - cut n (captured n) x := by
  rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.mpr (approxLe n x))]
  apply le_of_mul_le_mul_right _ (targetPos x)
  calc
    _ = (|w| * target x) * (target x - cut n (approx n) x) := by ring
    _ ≤ env x * (target x - cut n (approx n) x) :=
      mul_le_mul_of_nonneg_right (envBound x w hw) (sub_nonneg.mpr (approxLe n x))
    _ ≤ _ := by
      rw [mul_sub, sub_mul]
      exact sub_le_sub_left (captureBounds n x).2 _

private lemma captureLim (x : ℝ) :
    Tendsto (fun n => cut n (captured n) x) atTop (𝓝 (env x)) := by
  have hq : Tendsto (fun n => (binomExp n (-(1/2))).eval x * (binomExp n (1/2)).eval x)
      atTop (𝓝 1) := by
    have h := (binLim x (-(1/2))).mul (binLim x (1/2))
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero] at h
    exact h
  have hl : Tendsto (fun n => (leftMass n).eval x) atTop (𝓝 (Φ x)) := by
    apply (massLim (Iic x)).congr'
    filter_upwards [inside x] with n hx
    exact (leftEq hx).symm
  have h := ((((binLim x (-(1/8))).const_mul (c * exp 4)).mul (hq.pow 2)).mul hl).mul
    (recipLim x)
  rw [one_pow, mul_one, mul_assoc _ (Φ x), mul_one_div, div_self (cdfp x).ne', mul_one] at h
  apply h.congr'
  filter_upwards [inside x] with n hn
  rw [cut, indicator_of_mem hn]
  simp only [captured, eval_mul, eval_C, eval_pow]

private lemma errEq (n : ℕ) :
    errorBound n = (∫ x, env x) - ∫ x, cut n (captured n) x := by
  rw [errorBound, area_eq]
  unfold env
  rw [integral_const_mul, integral_gaussian]

private lemma errLim : Tendsto errorBound atTop (𝓝 0) := by
  have h : Tendsto (fun n => ∫ x, cut n (captured n) x) atTop (𝓝 (∫ x, env x)) := by
    apply tendsto_integral_of_dominated_convergence env
      (fun n => (cutInt n _).aestronglyMeasurable) envInt
    · exact fun n => Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (captureBounds n x).1]
        exact capturedLe n x
    · exact Eventually.of_forall captureLim
  have ht := h.const_sub (∫ x, env x)
  rw [sub_self] at ht
  exact ht.congr (fun n => (errEq n).symm)

private lemma integralError (n : ℕ) (p : ℝ[X]) (hw : ∀ x : ℝ, |p.eval x| ≤ exp |x|) :
    |(∫ x, p.eval x * target x) - area n (p * approx n)| ≤ errorBound n := by
  rw [area_eq, errEq, ← integral_sub (weightedInt p hw) (cutInt n _),
    ← integral_sub envInt (cutInt n _), ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono ((weightedInt p hw).sub (cutInt n (p * approx n))).norm
    (envInt.sub (cutInt n (captured n)))
  intro x
  have hm : cut n (p * approx n) x = p.eval x * cut n (approx n) x := by
    unfold cut
    by_cases hx : x ∈ Ioc (-radius n) (radius n)
    · rw [indicator_of_mem hx, indicator_of_mem hx, eval_mul]
    · rw [indicator_of_notMem hx, indicator_of_notMem hx, mul_zero]
  simp only [Pi.sub_apply, Real.norm_eq_abs, hm]
  exact pointError n x _ (hw x)

private lemma oneWeight (x : ℝ) : |(1 : ℝ[X]).eval x| ≤ exp |x| := by
  rw [eval_one, abs_one]
  exact Real.one_le_exp (abs_nonneg x)

private lemma xWeight (x : ℝ) : |(X : ℝ[X]).eval x| ≤ exp |x| := by
  rw [eval_X]
  linarith [Real.add_one_le_exp |x|]

end OMA.S_mo_138630_c2

open OMA.S_mo_138630_c2

theorem OMA.solution : type_of% @OMA.S_mo_138630_c2.main := by
  refine ⟨?_, ?_, fun n => ⟨?_, ?_⟩, errLim⟩
  · simpa only [eval_one, one_mul, target] using weightedInt 1 oneWeight
  · simpa only [eval_X, target, mul_div_assoc] using weightedInt X xWeight
  · simpa only [eval_one, one_mul, target] using integralError n 1 oneWeight
  · simpa only [eval_X, target, mul_div_assoc] using integralError n X xWeight

end

