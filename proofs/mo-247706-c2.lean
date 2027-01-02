import OMAStatements.S_mo_247706_c2
import Mathlib

open Filter Topology OMA.S_mo_247706_c2 ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace Taub

/-! ### The change of variables -/

lemma ratio_lim : Tendsto (fun y : ℝ => (1 - Real.exp (-y)) / y) (𝓝[≠] 0) (𝓝 1) := by
  have h1 : HasDerivAt (fun y : ℝ => 1 - Real.exp (-y)) 1 0 := by
    have := ((hasDerivAt_neg (0 : ℝ)).exp).const_sub 1
    simpa using this
  refine (hasDerivAt_iff_tendsto_slope.1 h1).congr fun y => ?_
  simp [slope_def_field]

lemma exp_tend : Tendsto (fun y : ℝ => Real.exp (-y)) (𝓝[>] 0) (𝓝[<] 1) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : Continuous fun y : ℝ => Real.exp (-y) := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with y hy
    have hy' : 0 < y := hy
    exact Real.exp_lt_one_iff.2 (by linarith)

lemma log_tend : Tendsto (fun x : ℝ => -Real.log x) (𝓝[<] 1) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
  · have : ContinuousAt (fun x : ℝ => -Real.log x) 1 := (Real.continuousAt_log one_ne_zero).neg
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
    have := Real.log_neg hx.1 hx.2
    simpa using this

lemma exp_pow (y : ℝ) (n : ℕ) : Real.exp (-y) ^ n = Real.exp (-(n * y)) := by
  rw [← Real.exp_nat_mul]; ring_nf

lemma power_iff_laplace (a : ℕ → ℝ) (A : ℝ) : PowerHyp a A ↔ LaplaceHyp a A := by
  have hR : Tendsto (fun y : ℝ => (1 - Real.exp (-y)) / y) (𝓝[>] 0) (𝓝 1) :=
    ratio_lim.mono_left (nhdsWithin_mono _ fun y hy => (ne_of_gt hy))
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun y hy => ?_, ?_⟩
    · have := h1 (Real.exp (-y)) ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩
      simpa only [exp_pow] using this
    · have h3 := (h2.comp exp_tend).div hR one_ne_zero
      rw [div_one] at h3
      refine h3.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with y hy
      have hy' : 0 < y := hy
      have h4 : 1 - Real.exp (-y) ≠ 0 := by
        have := Real.exp_lt_one_iff.2 (show -y < 0 by linarith)
        linarith
      simp only [Pi.div_apply, Function.comp, exp_pow]
      field_simp
  · rintro ⟨h1, h2⟩
    refine ⟨fun x hx => ?_, ?_⟩
    · have := h1 (-Real.log x) (by have := Real.log_neg hx.1 hx.2; linarith)
      simpa only [← exp_pow, neg_neg, Real.exp_log hx.1] using this
    · have h3 := (h2.comp log_tend).mul (hR.comp log_tend)
      rw [mul_one] at h3
      refine h3.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with x hx
      have := Real.log_neg hx.1 hx.2
      simp only [Function.comp, ← exp_pow, neg_neg, Real.exp_log hx.1]
      have hL : Real.log x ≠ 0 := this.ne
      field_simp

/-! ### Karamata -/

section karamata
variable {a : ℕ → ℝ} {A : ℝ}

noncomputable def S (a : ℕ → ℝ) (x : ℝ) (g : ℝ → ℝ) : ℝ := ∑' n : ℕ, a n * x ^ n * g (x ^ n)

lemma pow_mem {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) (n : ℕ) : x ^ n ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pow_nonneg hx.1.le _, pow_le_one₀ hx.1.le hx.2.le⟩

lemma summ (ha : ∀ n, 0 ≤ a n) (h : PowerHyp a A) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) {g : ℝ → ℝ}
    {C : ℝ} (hg : ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t| ≤ C) : Summable fun n : ℕ => a n * x ^ n * g (x ^ n) := by
  refine Summable.of_norm_bounded ((h.1 x hx).mul_right C) fun n => ?_
  have h1 : 0 ≤ a n * x ^ n := mul_nonneg (ha n) (pow_nonneg hx.1.le _)
  rw [norm_mul, Real.norm_of_nonneg h1]
  exact mul_le_mul_of_nonneg_left (hg _ (pow_mem hx n)) h1

lemma bdd {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc 0 1)) : ∃ C, ∀ t ∈ Set.Icc (0 : ℝ) 1, |g t| ≤ C :=
  isCompact_Icc.exists_bound_of_continuousOn hg

lemma near_one : ∀ᶠ x in 𝓝[<] (1 : ℝ), x ∈ Set.Ioo (0 : ℝ) 1 :=
  Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)

lemma A_nonneg (ha : ∀ n, 0 ≤ a n) (h : PowerHyp a A) : 0 ≤ A := by
  refine ge_of_tendsto h.2 ?_
  filter_upwards [near_one] with x hx
  exact mul_nonneg (by linarith [hx.2]) (tsum_nonneg fun n => mul_nonneg (ha n) (pow_nonneg hx.1.le _))

lemma lim_pow (h : PowerHyp a A) (k : ℕ) :
    Tendsto (fun x => (1 - x) * S a x (fun t => t ^ k)) (𝓝[<] 1) (𝓝 (A * ∫ t in (0 : ℝ)..1, t ^ k)) := by
  have h1 : Tendsto (fun x : ℝ => x ^ (k + 1)) (𝓝[<] 1) (𝓝[<] 1) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun x : ℝ => x ^ (k + 1) := by fun_prop
      simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [near_one] with x hx
      exact pow_lt_one₀ hx.1.le hx.2 (Nat.succ_ne_zero k)
  have h2 : Tendsto (fun x : ℝ => ∑ i ∈ Finset.range (k + 1), x ^ i) (𝓝[<] 1) (𝓝 (k + 1)) := by
    have : Continuous fun x : ℝ => ∑ i ∈ Finset.range (k + 1), x ^ i := by fun_prop
    have h3 := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa using h3
  have h3 := (h.2.comp h1).div h2 (by positivity)
  have h4 : A * ∫ t in (0 : ℝ)..1, t ^ k = A / (k + 1) := by rw [integral_pow]; simp [div_eq_mul_inv]
  rw [h4]
  refine h3.congr' ?_
  filter_upwards [near_one] with x hx
  have h5 : (∑ i ∈ Finset.range (k + 1), x ^ i) * (1 - x) = 1 - x ^ (k + 1) := geom_sum_mul_neg x (k + 1)
  have h6 : 0 < ∑ i ∈ Finset.range (k + 1), x ^ i :=
    Finset.sum_pos (fun i _ => pow_pos hx.1 i) ⟨0, by simp⟩
  have h7 : S a x (fun t => t ^ k) = ∑' n : ℕ, a n * (x ^ (k + 1)) ^ n := by
    unfold S
    refine tsum_congr fun n => ?_
    beta_reduce
    rw [← pow_mul, ← pow_mul, mul_assoc, ← pow_add]; congr 2; ring
  simp only [Pi.div_apply, Function.comp]
  rw [h7, ← h5]
  field_simp

lemma lim_poly (ha : ∀ n, 0 ≤ a n) (h : PowerHyp a A) (p : Polynomial ℝ) :
    Tendsto (fun x => (1 - x) * S a x (fun t => p.eval t)) (𝓝[<] 1)
      (𝓝 (A * ∫ t in (0 : ℝ)..1, p.eval t)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h1 := hp.add hq
    have h2 : A * (∫ t in (0 : ℝ)..1, (p + q).eval t) =
        A * (∫ t in (0 : ℝ)..1, p.eval t) + A * ∫ t in (0 : ℝ)..1, q.eval t := by
      simp only [Polynomial.eval_add]
      rw [intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
        (q.continuous.intervalIntegrable _ _)]; ring
    rw [h2]
    refine h1.congr' ?_
    filter_upwards [near_one] with x hx
    obtain ⟨C, hC⟩ := bdd p.continuous.continuousOn
    obtain ⟨D, hD⟩ := bdd q.continuous.continuousOn
    unfold S
    rw [← mul_add, ← (summ ha h hx hC).tsum_add (summ ha h hx hD)]
    congr 1
    refine tsum_congr fun n => ?_
    beta_reduce
    rw [Polynomial.eval_add]; ring
  | monomial k c =>
    have h1 := (lim_pow h k).const_mul c
    have h2 : A * (∫ t in (0 : ℝ)..1, (Polynomial.monomial k c).eval t) =
        c * (A * ∫ t in (0 : ℝ)..1, t ^ k) := by
      simp only [Polynomial.eval_monomial]
      rw [intervalIntegral.integral_const_mul]; ring
    rw [h2]
    refine h1.congr fun x => ?_
    have : S a x (fun t => (Polynomial.monomial k c).eval t) = c * S a x (fun t => t ^ k) := by
      unfold S
      rw [← tsum_mul_left]
      refine tsum_congr fun n => ?_
      beta_reduce
      rw [Polynomial.eval_monomial]; ring
    rw [this]; ring

lemma lim_cont (ha : ∀ n, 0 ≤ a n) (h : PowerHyp a A) {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (fun x => (1 - x) * S a x g) (𝓝[<] 1) (𝓝 (A * ∫ t in (0 : ℝ)..1, g t)) := by
  have hA := A_nonneg ha h
  rw [Metric.tendsto_nhds]
  intro ε hε
  set η := ε / (4 * (A + 1)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg.continuousOn η hη0
  have h1 := Metric.tendsto_nhds.1 (lim_poly ha h p) (ε / 4) (by positivity)
  have h2 := h.2.eventually (gt_mem_nhds (show A < A + 1 by linarith))
  obtain ⟨C, hC⟩ := bdd hg.continuousOn
  obtain ⟨D, hD⟩ := bdd p.continuous.continuousOn
  have h3 : |(∫ t in (0 : ℝ)..1, p.eval t) - ∫ t in (0 : ℝ)..1, g t| ≤ η := by
    rw [← intervalIntegral.integral_sub (p.continuous.intervalIntegrable _ _) (hg.intervalIntegrable _ _)]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun t => p.eval t - g t) (C := η) (fun t ht => by
        rw [Set.uIoc_of_le zero_le_one] at ht
        exact (hp t ⟨ht.1.le, ht.2⟩).le)
    simpa using this
  filter_upwards [near_one, h1, h2] with x hx h1 h2
  have hx1 : 0 < 1 - x := by linarith [hx.2]
  have h4 : |(1 - x) * S a x g - (1 - x) * S a x (fun t => p.eval t)| ≤ η * (A + 1) := by
    rw [← mul_sub, abs_mul, abs_of_pos hx1]
    have e : S a x g - S a x (fun t => p.eval t) =
        ∑' n : ℕ, (a n * x ^ n * g (x ^ n) - a n * x ^ n * p.eval (x ^ n)) :=
      ((summ ha h hx hC).tsum_sub (summ ha h hx hD)).symm
    have h5 : |S a x g - S a x (fun t => p.eval t)| ≤ (∑' n : ℕ, a n * x ^ n) * η := by
      rw [e, ← tsum_mul_right, ← Real.norm_eq_abs]
      refine tsum_of_norm_bounded ((h.1 x hx).mul_right η).hasSum fun n => ?_
      have h6 : 0 ≤ a n * x ^ n := mul_nonneg (ha n) (pow_nonneg hx.1.le _)
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg h6, Real.norm_eq_abs, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (hp _ (pow_mem hx n)).le h6
    calc (1 - x) * |S a x g - S a x (fun t => p.eval t)| ≤ (1 - x) * ((∑' n : ℕ, a n * x ^ n) * η) := by gcongr
      _ = ((1 - x) * ∑' n : ℕ, a n * x ^ n) * η := by ring
      _ ≤ (A + 1) * η := by gcongr
      _ = _ := by ring
  have h5 : |A * (∫ t in (0 : ℝ)..1, p.eval t) - A * ∫ t in (0 : ℝ)..1, g t| ≤ (A + 1) * η := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hA]
    exact mul_le_mul (by linarith) h3 (abs_nonneg _) (by linarith)
  have h6 : (A + 1) * η = ε / 4 := by rw [hη]; field_simp
  rw [Real.dist_eq] at h1 ⊢
  rw [mul_comm η] at h4
  rw [h6] at h4 h5
  rw [abs_lt] at h1 ⊢
  rw [abs_le] at h4 h5
  constructor <;> linarith [h1.1, h1.2, h4.1, h4.2, h5.1, h5.2]

/-- cut-off: `0` below `u`, `1` above `u + δ` -/
noncomputable def cut (u δ t : ℝ) : ℝ := min 1 (max 0 ((t - u) / δ))

lemma cut_nonneg (u δ t : ℝ) : 0 ≤ cut u δ t := le_min zero_le_one (le_max_left _ _)
lemma cut_le (u δ t : ℝ) : cut u δ t ≤ 1 := min_le_left _ _
lemma cut_zero {u δ t : ℝ} (hδ : 0 < δ) (h : t ≤ u) : cut u δ t = 0 := by
  have : (t - u) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  rw [cut, max_eq_left this, min_eq_right zero_le_one]
lemma cut_one {u δ t : ℝ} (hδ : 0 < δ) (h : u + δ ≤ t) : cut u δ t = 1 := by
  have : 1 ≤ (t - u) / δ := by rw [le_div_iff₀ hδ]; linarith
  rw [cut, min_eq_left (this.trans (le_max_right _ _))]

noncomputable def hh (c u δ t : ℝ) : ℝ := cut u δ t * (max t c)⁻¹

lemma hh_cont {c u δ : ℝ} (hc : 0 < c) : Continuous (hh c u δ) := by
  unfold hh cut
  refine Continuous.mul (by fun_prop) (Continuous.inv₀ (by fun_prop) fun t => ?_)
  exact (lt_max_of_lt_right hc).ne'

lemma hh_nonneg {c u δ t : ℝ} (hc : 0 < c) : 0 ≤ hh c u δ t :=
  mul_nonneg (cut_nonneg _ _ _) (inv_nonneg.2 (lt_max_of_lt_right hc).le)

lemma upper_int {c δ : ℝ} (hc : 0 < c) (hc1 : c < 1) (hδ : 0 < δ) (hδc : δ < c) :
    ∫ t in (0 : ℝ)..1, hh c (c - δ) δ t ≤ -Real.log c + δ / c := by
  have hi : ∀ u v, IntervalIntegrable (hh c (c - δ) δ) MeasureTheory.volume u v := fun u v =>
    (hh_cont hc).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (c - δ)) (hi (c - δ) 1),
    ← intervalIntegral.integral_add_adjacent_intervals (hi (c - δ) c) (hi c 1)]
  have h1 : ∫ t in (0 : ℝ)..(c - δ), hh c (c - δ) δ t = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
    · simp
    · intro t ht
      rw [Set.uIcc_of_le (by linarith)] at ht
      simp only [hh]; rw [cut_zero hδ ht.2, zero_mul]
  have h2 : ∫ t in (c - δ)..c, hh c (c - δ) δ t ≤ δ / c := by
    have := intervalIntegral.integral_mono_on (a := c - δ) (b := c) (by linarith) (hi _ _)
      (intervalIntegrable_const (c := c⁻¹)) (fun t ht => by
        simp only [hh]; rw [max_eq_right ht.2]
        exact mul_le_of_le_one_left (inv_nonneg.2 hc.le) (cut_le _ _ _))
    refine this.trans (le_of_eq ?_)
    simp [div_eq_mul_inv]
  have h3 : ∫ t in c..1, hh c (c - δ) δ t = -Real.log c := by
    rw [intervalIntegral.integral_congr (g := fun t => t⁻¹), integral_inv_of_pos hc one_pos, one_div,
      Real.log_inv]
    intro t ht
    rw [Set.uIcc_of_le hc1.le] at ht
    simp only [hh]; rw [cut_one hδ (by linarith [ht.1]), max_eq_left ht.1, one_mul]
  linarith

lemma lower_int {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ) (hδc : c + δ < 1) :
    -Real.log c - δ / c ≤ ∫ t in (0 : ℝ)..1, hh c c δ t := by
  have hi : ∀ u v, IntervalIntegrable (hh c c δ) MeasureTheory.volume u v := fun u v =>
    (hh_cont hc).intervalIntegrable _ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (c + δ)) (hi (c + δ) 1)]
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..(c + δ), hh c c δ t :=
    intervalIntegral.integral_nonneg (by linarith) fun t _ => hh_nonneg hc
  have h3 : ∫ t in (c + δ)..1, hh c c δ t = -Real.log (c + δ) := by
    rw [intervalIntegral.integral_congr (g := fun t => t⁻¹), integral_inv_of_pos (by linarith) one_pos,
      one_div, Real.log_inv]
    intro t ht
    rw [Set.uIcc_of_le hδc.le] at ht
    simp only [hh]; rw [cut_one hδ ht.1, max_eq_left (by linarith [ht.1]), one_mul]
  have h4 : Real.log (c + δ) ≤ Real.log c + δ / c := by
    rw [show c + δ = c * (1 + δ / c) by field_simp, Real.log_mul hc.ne' (by positivity)]
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + δ / c by positivity)
    linarith
  linarith

lemma karamata (ha : ∀ n, 0 ≤ a n) (h : PowerHyp a A) : PartialSums a A := by
  have hA := A_nonneg ha h
  set c : ℝ := Real.exp (-1) with hc
  have hc0 : 0 < c := Real.exp_pos _
  have hc1 : c < 1 := Real.exp_lt_one_iff.2 (by norm_num)
  have hlog : Real.log c = -1 := Real.log_exp _
  let x : ℕ → ℝ := fun N => Real.exp (-(1 / (N : ℝ)))
  have hinv : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_atTop_nhds_zero_nat, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : (0 : ℝ) < N := by exact_mod_cast hN
    exact Set.mem_Ioi.2 (by positivity)
  have hx : Tendsto x atTop (𝓝[<] 1) := exp_tend.comp hinv
  let s : ℕ → ℝ := fun N => ∑ k ∈ Finset.range (N + 1), a k
  have hxpow : ∀ N : ℕ, 0 < N → ∀ n : ℕ, x N ^ n = Real.exp (-((n : ℝ) / N)) := by
    intro N _ n; simp only [x]; rw [exp_pow]; congr 2; ring
  have hxI : ∀ N : ℕ, 0 < N → x N ∈ Set.Ioo (0 : ℝ) 1 := by
    intro N hN
    have : (0 : ℝ) < N := by exact_mod_cast hN
    refine ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 ?_⟩
    have : 0 < 1 / (N : ℝ) := by positivity
    linarith
  have hge : ∀ N : ℕ, 0 < N → ∀ n ≤ N, c ≤ x N ^ n := by
    intro N hN n hn
    have h0 : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 : (n : ℝ) ≤ N := by exact_mod_cast hn
    rw [hxpow N hN, hc]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [div_le_one h0]; exact h1
  have hlt : ∀ N : ℕ, 0 < N → ∀ n, N < n → x N ^ n ≤ c := by
    intro N hN n hn
    have h0 : (0 : ℝ) < N := by exact_mod_cast hN
    have h1 : (N : ℝ) ≤ n := by exact_mod_cast hn.le
    rw [hxpow N hN, hc]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [one_le_div h0]; exact h1
  have hup : ∀ δ, 0 < δ → ∀ N : ℕ, 0 < N → s N ≤ S a (x N) (hh c (c - δ) δ) := by
    intro δ hδ N hN
    obtain ⟨C, hC⟩ := bdd (hh_cont (u := c - δ) (δ := δ) hc0).continuousOn
    have hsum := summ ha h (hxI N hN) hC
    refine le_trans (le_of_eq ?_) (hsum.sum_le_tsum (Finset.range (N + 1)) fun n _ => ?_)
    · refine Finset.sum_congr rfl fun n hn => ?_
      have h1 := hge N hN n (by have := Finset.mem_range.1 hn; omega)
      have h2 : 0 < x N ^ n := pow_pos (hxI N hN).1 _
      rw [hh, cut_one hδ (by linarith), max_eq_left h1, one_mul]; field_simp
    · exact mul_nonneg (mul_nonneg (ha n) (pow_nonneg (hxI N hN).1.le _)) (hh_nonneg hc0)
  have hlow : ∀ δ, 0 < δ → ∀ N : ℕ, 0 < N → S a (x N) (hh c c δ) ≤ s N := by
    intro δ hδ N hN
    unfold S
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · refine Finset.sum_le_sum fun n hn => ?_
      have h1 := hge N hN n (by have := Finset.mem_range.1 hn; omega)
      have h2 : 0 < x N ^ n := pow_pos (hxI N hN).1 _
      rw [hh, max_eq_left h1]
      calc a n * x N ^ n * (cut c δ (x N ^ n) * (x N ^ n)⁻¹) = a n * cut c δ (x N ^ n) := by field_simp
        _ ≤ a n * 1 := mul_le_mul_of_nonneg_left (cut_le _ _ _) (ha n)
        _ = a n := mul_one _
    · intro n hn
      have h1 := hlt N hN n (by simpa using hn)
      rw [hh, cut_zero hδ h1]; ring
  have hmain : Tendsto (fun N => (1 - x N) * s N) atTop (𝓝 A) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hδc, hδ1, hδA⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < c ∧ c + δ < 1 ∧ A * (δ / c) < ε / 2 := by
      refine ⟨min (min (c / 2) ((1 - c) / 2)) (ε * c / (4 * (A + 1))), ?_, ?_, ?_, ?_⟩
      · refine lt_min (lt_min (by linarith) (by linarith)) (by positivity)
      · exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (by linarith))
      · have := (min_le_left (min (c / 2) ((1 - c) / 2)) (ε * c / (4 * (A + 1)))).trans (min_le_right _ _)
        linarith
      · have h1 := min_le_right (min (c / 2) ((1 - c) / 2)) (ε * c / (4 * (A + 1)))
        calc _ ≤ A * (ε * c / (4 * (A + 1)) / c) := by gcongr
          _ = ε / 4 * (A / (A + 1)) := by field_simp
          _ ≤ ε / 4 * 1 := by
            gcongr
            rw [div_le_one (by positivity)]; linarith
          _ < ε / 2 := by linarith
    have u1 := Metric.tendsto_nhds.1 ((lim_cont ha h (hh_cont (u := c - δ) (δ := δ) hc0)).comp hx) (ε / 2) (by linarith)
    have u2 := Metric.tendsto_nhds.1 ((lim_cont ha h (hh_cont (u := c) (δ := δ) hc0)).comp hx) (ε / 2) (by linarith)
    filter_upwards [u1, u2, eventually_gt_atTop 0] with N u1 u2 hN
    have i1 := mul_le_mul_of_nonneg_left (upper_int hc0 hc1 hδ hδc) hA
    have i2 := mul_le_mul_of_nonneg_left (lower_int hc0 hδ hδ1) hA
    rw [hlog] at i1 i2
    have hx1 : 0 ≤ 1 - x N := by linarith [(hxI N hN).2]
    have j1 := mul_le_mul_of_nonneg_left (hup δ hδ N hN) hx1
    have j2 := mul_le_mul_of_nonneg_left (hlow δ hδ N hN) hx1
    rw [Real.dist_eq, abs_lt] at u1 u2 ⊢
    simp only [Function.comp] at u1 u2
    constructor <;> nlinarith [u1.1, u1.2, u2.1, u2.2]
  have hR : Tendsto (fun N : ℕ => (1 - x N) / (1 / (N : ℝ))) atTop (𝓝 1) :=
    (ratio_lim.mono_left (nhdsWithin_mono _ fun y hy => (ne_of_gt hy))).comp hinv
  have h1 := hmain.div hR one_ne_zero
  rw [div_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  have h2 : 1 - x N ≠ 0 := by have := (hxI N hN).2; linarith
  simp only [Pi.div_apply, s]
  field_simp

end karamata

/-! ### Statement C and the Moebius function -/

lemma moebius_sum (n : ℕ+) : ∑ d ∈ (n : ℕ).divisorsAntidiagonal, ((μ d.1 : ℤ) : ℝ) = if n = 1 then 1 else 0 := by
  have h1 := congrArg (fun f : ArithmeticFunction ℤ => f (n : ℕ)) moebius_mul_coe_zeta
  simp only [mul_apply, one_apply] at h1
  have h2 : ∑ d ∈ (n : ℕ).divisorsAntidiagonal, (μ d.1 : ℤ) = if (n : ℕ) = 1 then 1 else 0 := by
    rw [← h1]
    refine Finset.sum_congr rfl fun d hd => ?_
    have : d.2 ≠ 0 := by
      have := Nat.mem_divisorsAntidiagonal.1 hd
      rintro h; rw [h, mul_zero] at this; exact this.2 this.1.symm
    simp [this]
  have h3 := congrArg (fun z : ℤ => (z : ℝ)) h2
  push_cast at h3
  rw [h3]
  by_cases h : n = 1
  · simp [h]
  · have : (n : ℕ) ≠ 1 := by simpa using h
    simp [h, this]

lemma lambert {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    ∑' n : ℕ+, ((μ n : ℤ) : ℝ) * x ^ (n : ℕ) / (1 - x ^ (n : ℕ)) = x := by
  have hn : ‖x‖ < 1 := by rw [Real.norm_of_nonneg hx.1.le]; exact hx.2
  let f : ℕ+ × ℕ+ → ℝ := fun c => ((μ c.1 : ℤ) : ℝ) * x ^ (c.1 * c.2 : ℕ)
  have hf : Summable f := by
    refine Summable.of_norm_bounded (summable_prod_mul_pow (𝕜 := ℝ) 0 hn) fun c => ?_
    have h1 : |((μ c.1 : ℤ) : ℝ)| ≤ 1 := by exact_mod_cast abs_moebius_le_one (n := (c.1 : ℕ))
    have h2 : 0 ≤ x ^ (c.1 * c.2 : ℕ) := pow_nonneg hx.1.le _
    simp only [f]
    rw [norm_mul, Real.norm_of_nonneg h2, pow_zero]
    exact mul_le_mul_of_nonneg_right h1 h2
  have h1 : ∑' c, f c = ∑' n : ℕ+, ((μ n : ℤ) : ℝ) * x ^ (n : ℕ) / (1 - x ^ (n : ℕ)) := by
    rw [hf.tsum_prod]
    refine tsum_congr fun n => ?_
    have h2 : ‖x ^ (n : ℕ)‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hn n.ne_zero
    simp only [f]
    rw [tsum_mul_left, mul_div_assoc]
    congr 1
    have h3 := tsum_pnat_eq_tsum_succ (f := fun m => (x ^ (n : ℕ)) ^ m)
    simp only [← pow_mul] at h3
    rw [h3]
    have h4 := tsum_geometric_of_norm_lt_one h2
    rw [div_eq_mul_inv, ← h4, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [← pow_mul, ← pow_add]; congr 1; ring
  have h0 := Summable.tsum_sigma (sigmaAntidiagonalEquivProd.summable_iff.2 hf)
  simp only [Function.comp_def] at h0
  rw [← h1, ← sigmaAntidiagonalEquivProd.tsum_eq, h0]
  have h2 : ∀ n : ℕ+, ∑' c : (n : ℕ).divisorsAntidiagonal, f (sigmaAntidiagonalEquivProd ⟨n, c⟩) =
      if n = 1 then x else 0 := by
    intro n
    have h3 : ∀ c : (n : ℕ).divisorsAntidiagonal, f (sigmaAntidiagonalEquivProd ⟨n, c⟩) =
        ((μ c.1.1 : ℤ) : ℝ) * x ^ (n : ℕ) := by
      intro c
      have h4 := (Nat.mem_divisorsAntidiagonal.1 c.2).1
      have h5 : f (sigmaAntidiagonalEquivProd ⟨n, c⟩) = ((μ c.1.1 : ℤ) : ℝ) * x ^ (c.1.1 * c.1.2) := rfl
      rw [h5, h4]
    rw [tsum_congr h3, tsum_fintype, ← Finset.sum_mul,
      Finset.sum_coe_sort (n : ℕ).divisorsAntidiagonal (fun c => ((μ c.1 : ℤ) : ℝ)), moebius_sum]
    by_cases h : n = 1
    · simp [h]
    · simp [h]
  rw [tsum_congr h2, tsum_ite_eq]

lemma c_moebius (h : StatementC) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, (μ n : ℝ) / n) atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun n => (μ n : ℝ) / (2 * n)
  have hna : ∀ n : ℕ, n * a n = (μ n : ℝ) / 2 := by
    intro n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have : (0 : ℝ) < n := by exact_mod_cast hn
      simp only [a]; field_simp
  have hmu : ∀ n : ℕ, |(μ n : ℝ)| ≤ 1 := fun n => by exact_mod_cast abs_moebius_le_one (n := n)
  have hsum : ∀ x ∈ Set.Ioo (0 : ℝ) 1, Summable fun n : ℕ => n * a n * x ^ n / (1 - x ^ n) := by
    intro x hx
    have hn : ‖x‖ < 1 := by rw [Real.norm_of_nonneg hx.1.le]; exact hx.2
    refine Summable.of_norm_bounded (summable_norm_pow_mul_geometric_div_one_sub (𝕜 := ℝ) 0 hn) fun n => ?_
    have h1 : 0 ≤ x ^ n / (1 - x ^ n) := div_nonneg (pow_nonneg hx.1.le _)
      (by linarith [pow_le_one₀ (n := n) hx.1.le hx.2.le])
    rw [hna, pow_zero, one_mul, mul_div_assoc, norm_mul, Real.norm_of_nonneg h1]
    refine mul_le_of_le_one_left h1 ?_
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_two]
    linarith [hmu n]
  have htsum : ∀ x ∈ Set.Ioo (0 : ℝ) 1, ∑' n : ℕ, n * a n * x ^ n / (1 - x ^ n) = x / 2 := by
    intro x hx
    rw [(hsum x hx).tsum_eq_zero_add]
    have h1 := tsum_pnat_eq_tsum_succ (f := fun n : ℕ => n * a n * x ^ n / (1 - x ^ n))
    rw [← h1]
    have h2 : ∀ n : ℕ+, (n : ℕ) * a n * x ^ (n : ℕ) / (1 - x ^ (n : ℕ)) =
        1 / 2 * (((μ n : ℤ) : ℝ) * x ^ (n : ℕ) / (1 - x ^ (n : ℕ))) := by
      intro n; rw [hna]; ring
    rw [tsum_congr h2, tsum_mul_left, lambert hx]
    simp; ring
  have h1 := h a 0 (fun n _ => by
    rw [hna]; have := (abs_le.1 (hmu n)).1; linarith) hsum (by
      have h2 : Tendsto (fun x : ℝ => (1 - x) * (x / 2)) (𝓝[<] 1) (𝓝 0) := by
        have : Continuous fun x : ℝ => (1 - x) * (x / 2) := by fun_prop
        simpa using (this.tendsto 1).mono_left nhdsWithin_le_nhds
      refine h2.congr' ?_
      filter_upwards [near_one] with x hx
      rw [htsum x hx])
  have h2 := h1.const_mul 2
  rw [mul_zero] at h2
  refine h2.congr fun N => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.1 hn).1
  simp only [a]; field_simp

end Taub

theorem OMA.solution : type_of% @OMA.S_mo_247706_c2.main :=
  ⟨Taub.power_iff_laplace, fun _ _ ha h => Taub.karamata ha h,
    fun a A ha h => Taub.karamata ha ((Taub.power_iff_laplace a A).2 h), Taub.c_moebius⟩
