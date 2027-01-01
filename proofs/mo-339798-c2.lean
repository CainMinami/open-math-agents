import OMAStatements.S_mo_339798_c2
import Mathlib

/-!
All four questions of mo-339798: the semi-norm closure, density, and the density criterion for set-series.
Credit: @pankajarm. The criterion is the Hardy-Littlewood Tauberian theorem, proved by Karamata's method.
-/

namespace HD339798
open Filter Topology Set OMA.S_mo_339798_c2

/-! ### The mean and its square root -/

/-- the point of the circle -/
noncomputable def circ (r t : ℝ) : ℂ := r * Complex.exp (2 * Real.pi * t * Complex.I)

/-- square root of the mean -/
noncomputable def Rt (f : ℂ → ℂ) (r : ℝ) : ℝ := √(mean f r)

lemma mean_eq (f : ℂ → ℂ) (r : ℝ) : mean f r = (1 - r) * ∫ t in (0:ℝ)..1, ‖f (circ r t)‖ ^ 2 := rfl

lemma circ_norm {r : ℝ} (h : 0 ≤ r) (t : ℝ) : ‖circ r t‖ = r := by
  have : (2 * (Real.pi : ℂ) * t * Complex.I) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [circ, norm_mul, this, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_of_nonneg h]

lemma circ_cont (r : ℝ) : Continuous (circ r) := by unfold circ; fun_prop

lemma cont_circ {f : ℂ → ℂ} (hf : f ∈ A) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Continuous (fun t => f (circ r t)) :=
  (show DifferentiableOn ℂ f (Metric.ball 0 1) from hf).continuousOn.comp_continuous (circ_cont r)
    (fun t => by simpa [circ_norm h0] using h1)

lemma mink {F G : ℝ → ℂ} (hF : Continuous F) (hG : Continuous G) :
    √(∫ t in (0:ℝ)..1, ‖F t + G t‖ ^ 2) ≤
      √(∫ t in (0:ℝ)..1, ‖F t‖ ^ 2) + √(∫ t in (0:ℝ)..1, ‖G t‖ ^ 2) := by
  set a := ∫ t in (0:ℝ)..1, ‖F t‖ ^ 2 with ha
  set b := ∫ t in (0:ℝ)..1, ‖G t‖ ^ 2 with hb
  set c := ∫ t in (0:ℝ)..1, ‖F t‖ * ‖G t‖ with hc
  have ia : IntervalIntegrable (fun t => ‖F t‖ ^ 2) MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have ib : IntervalIntegrable (fun t => ‖G t‖ ^ 2) MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have ic : IntervalIntegrable (fun t => ‖F t‖ * ‖G t‖) MeasureTheory.volume 0 1 :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have a0 : 0 ≤ a := intervalIntegral.integral_nonneg zero_le_one fun t _ => by positivity
  have b0 : 0 ≤ b := intervalIntegral.integral_nonneg zero_le_one fun t _ => by positivity
  have key : ∀ x y : ℝ, (∫ t in (0:ℝ)..1, (x * ‖F t‖ + y * ‖G t‖) ^ 2)
      = x ^ 2 * a + 2 * x * y * c + y ^ 2 * b := by
    intro x y
    rw [ha, hb, hc, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (ia.const_mul _) (ic.const_mul _),
      ← intervalIntegral.integral_add ((ia.const_mul _).add (ic.const_mul _)) (ib.const_mul _)]
    congr 1; funext t; ring
  have hd := discrim_le_zero (a := a) (b := 2 * c) (c := b) (fun x => by
    have h := key x 1
    have : 0 ≤ ∫ t in (0:ℝ)..1, (x * ‖F t‖ + 1 * ‖G t‖) ^ 2 :=
      intervalIntegral.integral_nonneg zero_le_one fun t _ => by positivity
    nlinarith)
  have hcs : c ≤ √a * √b := by
    rw [← Real.sqrt_mul a0]
    apply Real.le_sqrt_of_sq_le
    unfold discrim at hd; nlinarith
  apply Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h1 : (∫ t in (0:ℝ)..1, ‖F t + G t‖ ^ 2) ≤ ∫ t in (0:ℝ)..1, (1 * ‖F t‖ + 1 * ‖G t‖) ^ 2 := by
    apply intervalIntegral.integral_mono_on zero_le_one
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    intro t _
    have := norm_add_le (F t) (G t)
    rw [one_mul, one_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  rw [key 1 1] at h1
  nlinarith [Real.sq_sqrt a0, Real.sq_sqrt b0]

lemma Rt_add {f g : ℂ → ℂ} (hf : f ∈ A) (hg : g ∈ A) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Rt (f + g) r ≤ Rt f r + Rt g r := by
  have h := mink (cont_circ hf h0 h1) (cont_circ hg h0 h1)
  have hs : 0 ≤ 1 - r := by linarith
  simp only [Rt, mean_eq, Real.sqrt_mul hs]
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _)

lemma mean_sub_comm (f g : ℂ → ℂ) (r : ℝ) : mean (f - g) r = mean (g - f) r := by
  simp only [mean, Pi.sub_apply, norm_sub_rev]

lemma Rt_sub_comm (f g : ℂ → ℂ) (r : ℝ) : Rt (f - g) r = Rt (g - f) r := by
  rw [Rt, mean_sub_comm]; rfl

lemma A_sub {f g : ℂ → ℂ} (hf : f ∈ A) (hg : g ∈ A) : f - g ∈ A :=
  DifferentiableOn.sub (show DifferentiableOn ℂ f _ from hf) (show DifferentiableOn ℂ g _ from hg)

lemma Rt_tri {f g : ℂ → ℂ} (hf : f ∈ A) (hg : g ∈ A) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    Rt f r ≤ Rt g r + Rt (f - g) r := by
  have := Rt_add hg (A_sub hf hg) h0 h1
  rwa [add_sub_cancel] at this

lemma near : ∀ᶠ r : ℝ in 𝓝[<] 1, 0 < r ∧ r < 1 := by
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0:ℝ) < 1)] with r hr using hr

lemma gap_symm (f g : ℂ → ℂ) : gap f g = gap g f := by
  simp only [gap, mean_sub_comm f g]

lemma ev_of_gap {f g : ℂ → ℂ} {e : ℝ} (he : 0 < e) (h : gap f g < ENNReal.ofReal e) :
    ∀ᶠ r in 𝓝[<] 1, Rt (f - g) r < e := by
  filter_upwards [eventually_lt_of_limsup_lt h] with r hr
  exact (ENNReal.ofReal_lt_ofReal_iff he).1 hr

lemma gap_le_of_ev {f g : ℂ → ℂ} {e : ℝ} (h : ∀ᶠ r in 𝓝[<] 1, Rt (f - g) r ≤ e) :
    gap f g ≤ ENNReal.ofReal e := by
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [h] with r hr using ENNReal.ofReal_le_ofReal hr

/-! ### Closure -/

/-- eventually bounded square root of the mean -/
def Bdd (f : ℂ → ℂ) : Prop := ∃ C : ℝ, ∀ᶠ r in 𝓝[<] 1, Rt f r ≤ C

lemma upper_iff {f : ℂ → ℂ} (hf : f ∈ A) : f ∈ UpperFinite ↔ Bdd f := by
  constructor
  · rintro ⟨_, h⟩
    refine ⟨(gap f 0).toReal + 1, ?_⟩
    have h2 : gap f 0 < ENNReal.ofReal ((gap f 0).toReal + 1) := by
      rw [ENNReal.lt_ofReal_iff_toReal_lt h.ne]; linarith
    have := ev_of_gap (by positivity) h2
    rw [sub_zero] at this
    exact this.mono fun r hr => hr.le
  · rintro ⟨C, h⟩
    refine ⟨hf, lt_of_le_of_lt (gap_le_of_ev (e := C) ?_) ENNReal.ofReal_lt_top⟩
    rwa [sub_zero]

lemma upper_closed {f : ℂ → ℂ} (hf : f ∈ A)
    (h : ∀ ε : ENNReal, 0 < ε → ∃ h ∈ UpperFinite, gap f h < ε) : f ∈ UpperFinite := by
  obtain ⟨g, hg, hfg⟩ := h (ENNReal.ofReal 1) (by simp)
  obtain ⟨C, hC⟩ := (upper_iff hg.1).1 hg
  refine (upper_iff hf).2 ⟨C + 1, ?_⟩
  filter_upwards [hC, ev_of_gap one_pos hfg, near] with r h1 h2 h3
  have := Rt_tri hf hg.1 h3.1.le h3.2
  linarith

lemma sq_Rt {f : ℂ → ℂ} {r : ℝ} (h : r < 1) : Rt f r ^ 2 = mean f r := by
  apply Real.sq_sqrt
  rw [mean_eq]
  exact mul_nonneg (by linarith)
    (intervalIntegral.integral_nonneg zero_le_one fun t _ => by positivity)

lemma fin_of_Rt {f : ℂ → ℂ} (hf : f ∈ A) {L : ℝ} (h : Tendsto (Rt f) (𝓝[<] 1) (𝓝 L)) :
    f ∈ FiniteNorm := by
  refine ⟨hf, L ^ 2, (h.pow 2).congr' ?_⟩
  filter_upwards [near] with r hr using sq_Rt hr.2

lemma fin_sub_H {f : ℂ → ℂ} (h : f ∈ FiniteNorm) : f ∈ H := by
  refine ⟨h.1, fun ε he => ⟨f, h, ?_⟩⟩
  have : gap f f ≤ ENNReal.ofReal 0 := gap_le_of_ev (Eventually.of_forall fun r => by
    simp [Rt, mean])
  simpa using lt_of_le_of_lt this (by simpa using he)

lemma H_eq : H = FiniteNorm := by
  apply Set.Subset.antisymm _ (fun f hf => fin_sub_H hf)
  rintro f ⟨hf, h⟩
  have hc : Cauchy (map (Rt f) (𝓝[<] 1)) := by
    rw [Metric.cauchy_iff]
    refine ⟨inferInstance, fun e he => ?_⟩
    obtain ⟨g, ⟨hg, L, hL⟩, hfg⟩ := h (ENNReal.ofReal (e / 4)) (by simpa using he)
    have hL' : Tendsto (Rt g) (𝓝[<] 1) (𝓝 (√L)) := hL.sqrt
    have h1 : ∀ᶠ r in 𝓝[<] 1, |Rt f r - √L| < e / 2 := by
      filter_upwards [Metric.tendsto_nhds.1 hL' (e / 4) (by positivity),
        ev_of_gap (by positivity) hfg, near] with r h1 h2 h3
      rw [Real.dist_eq, abs_lt] at h1
      have h4 := Rt_tri hf hg h3.1.le h3.2
      have h5 := Rt_tri hg hf h3.1.le h3.2
      rw [Rt_sub_comm] at h5
      rw [abs_lt]; constructor <;> linarith [h1.1, h1.2]
    refine ⟨{y | |y - √L| < e / 2}, h1, ?_⟩
    intro x hx y hy
    simp only [mem_ofPred_eq, abs_lt] at hx hy
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  obtain ⟨L, hL⟩ := cauchy_map_iff_exists_tendsto.1 hc
  exact fin_of_Rt hf hL

lemma H_class {f g : ℂ → ℂ} (hf : f ∈ H) (hg : g ∈ A) (h : gap f g = 0) : g ∈ H := by
  refine ⟨hg, fun ε he => ⟨f, H_eq ▸ hf, ?_⟩⟩
  rw [gap_symm, h]; exact he

lemma H_upper {f : ℂ → ℂ} (hf : f ∈ H) : f ∈ UpperFinite := by
  rw [H_eq] at hf
  obtain ⟨hA, L, hL⟩ := hf
  refine (upper_iff hA).2 ⟨√L + 1, ?_⟩
  have hL' : Tendsto (Rt f) (𝓝[<] 1) (𝓝 (√L)) := hL.sqrt
  filter_upwards [hL'.eventually (gt_mem_nhds (lt_add_one _))] with r hr using hr.le

/-! ### A function infinitely far from everything of finite norm -/

lemma far {f : ℂ → ℂ} (hf : f ∈ A) (h : Tendsto (mean f) (𝓝[<] 1) atTop) {g : ℂ → ℂ}
    (hg : g ∈ UpperFinite) : gap f g = ⊤ := by
  obtain ⟨C, hC⟩ := (upper_iff hg.1).1 hg
  have h1 : Tendsto (Rt f) (𝓝[<] 1) atTop := Real.tendsto_sqrt_atTop.comp h
  have h2 : Tendsto (fun r => Rt f r - C) (𝓝[<] 1) atTop := tendsto_atTop_add_const_right _ _ h1
  have h3 : Tendsto (Rt (f - g)) (𝓝[<] 1) atTop := by
    refine tendsto_atTop_mono' _ ?_ h2
    filter_upwards [hC, near] with r h4 h5
    have := Rt_tri hf hg.1 h5.1.le h5.2
    linarith
  exact (ENNReal.tendsto_ofReal_atTop.comp h3).limsup_eq

/-! ### Entire functions have mean tending to zero; Taylor polynomials -/

lemma entire_fin {f : ℂ → ℂ} (hf : Differentiable ℂ f) : f ∈ FiniteNorm := by
  refine ⟨hf.differentiableOn, 0, ?_⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
    hf.continuous.continuousOn
  have hlim : Tendsto (fun r : ℝ => (1 - r) * C ^ 2) (𝓝[<] 1) (𝓝 0) := by
    have : Tendsto (fun r : ℝ => (1 - r) * C ^ 2) (𝓝 1) (𝓝 ((1 - 1) * C ^ 2)) :=
      (by fun_prop : Continuous fun r : ℝ => (1 - r) * C ^ 2).tendsto 1
    rw [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [near] with r hr
    rw [← sq_Rt hr.2]; positivity
  · filter_upwards [near] with r hr
    rw [mean_eq]
    apply mul_le_mul_of_nonneg_left _ (by linarith [hr.2])
    have hc : Continuous fun t => ‖f (circ r t)‖ ^ 2 :=
      ((hf.continuous.comp (circ_cont r)).norm).pow 2
    calc (∫ t in (0:ℝ)..1, ‖f (circ r t)‖ ^ 2) ≤ ∫ _t in (0:ℝ)..1, C ^ 2 := by
          apply intervalIntegral.integral_mono_on zero_le_one (hc.intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _)
          intro t _
          refine pow_le_pow_left₀ (norm_nonneg _) (hC _ ?_) 2
          simpa [circ_norm hr.1.le] using hr.2.le
      _ = C ^ 2 := by simp

lemma inside {K : Set ℂ} (hK : K ⊆ Metric.ball 0 1) (hc : IsCompact K) :
    ∃ R : ℝ, 0 < R ∧ R < 1 ∧ ∀ z ∈ K, ‖z‖ < R := by
  obtain ⟨R, hR, h⟩ := exists_lt_subset_ball hc.isClosed hK
  refine ⟨max R (1 / 2), by positivity, max_lt hR (by norm_num), fun z hz => ?_⟩
  have := h hz
  rw [mem_ball_zero_iff] at this
  exact lt_of_lt_of_le this (le_max_left _ _)

lemma compact_dense : CompactDense H A := by
  intro f hf K hK hc e he
  obtain ⟨R, h0, h1, hR⟩ := inside hK hc
  lift R to NNReal using h0.le
  obtain ⟨S, hS1, hS2⟩ := exists_between h1
  lift S to NNReal using (h0.trans hS1).le
  have hd : DifferentiableOn ℂ f (Metric.closedBall 0 S) :=
    DifferentiableOn.mono (show DifferentiableOn ℂ f _ from hf)
      (Metric.closedBall_subset_ball hS2)
  have hp := hd.hasFPowerSeriesOnBall (by exact_mod_cast h0.trans hS1)
  have hu := hp.tendstoUniformlyOn (r' := R) (by exact_mod_cast hS1)
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformlyOn_iff.1 hu e he).exists
  refine ⟨fun y => (cauchyPowerSeries f 0 S).partialSum n y, fin_sub_H (entire_fin ?_), ?_⟩
  · simp only [FormalMultilinearSeries.partialSum, FormalMultilinearSeries.apply_eq_pow_smul_coeff]
    fun_prop
  · intro z hz
    have := hn z (by simpa using hR z hz)
    rwa [zero_add, dist_eq_norm] at this

/-! ### Set-series -/

/-- indicator coefficients -/
noncomputable def co (V : Set ℕ) (n : ℕ) : ℝ := by
  classical exact if n ∈ V then 1 else 0

lemma co_nonneg (V : Set ℕ) (n : ℕ) : 0 ≤ co V n := by unfold co; split_ifs <;> norm_num
lemma co_le (V : Set ℕ) (n : ℕ) : co V n ≤ 1 := by unfold co; split_ifs <;> norm_num

lemma ser_eq (V : Set ℕ) (z : ℂ) : setSeries V z = ∑' n, (co V n : ℂ) * z ^ n := by
  unfold setSeries
  rw [tsum_subtype V (fun n => z ^ n)]
  congr 1; funext n
  unfold co
  by_cases h : n ∈ V <;> simp [h]

lemma term_le (V : Set ℕ) (z : ℂ) (n : ℕ) : ‖(co V n : ℂ) * z ^ n‖ ≤ ‖z‖ ^ n := by
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (co_nonneg V n), norm_pow]
  exact mul_le_of_le_one_left (by positivity) (co_le V n)

lemma ser_A (V : Set ℕ) : setSeries V ∈ A := by
  intro z hz
  obtain ⟨R, h1, h2⟩ := exists_between (mem_ball_zero_iff.1 hz)
  have h0 : 0 ≤ R := (norm_nonneg z).trans h1.le
  have hd : DifferentiableOn ℂ (fun w => ∑' n, (co V n : ℂ) * w ^ n) (Metric.ball 0 R) := by
    refine Complex.differentiableOn_tsum_of_summable_norm (summable_geometric_of_lt_one h0 h2)
      (fun n => by fun_prop) Metric.isOpen_ball (fun n w hw => ?_)
    exact (term_le V w n).trans
      (pow_le_pow_left₀ (norm_nonneg _) (mem_ball_zero_iff.1 hw).le n)
  have : setSeries V = fun w => ∑' n, (co V n : ℂ) * w ^ n := funext (ser_eq V)
  rw [this]
  exact ((hd z (by simpa using h1)).differentiableAt
    (Metric.isOpen_ball.mem_nhds (by simpa using h1))).differentiableWithinAt

/-- the real generating function -/
noncomputable def G (V : Set ℕ) (x : ℝ) : ℝ := ∑' n, co V n * x ^ n

lemma G_summable (V : Set ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    Summable fun n => co V n * x ^ n :=
  Summable.of_nonneg_of_le (fun n => mul_nonneg (co_nonneg V n) (by positivity))
    (fun n => mul_le_of_le_one_left (by positivity) (co_le V n)) (summable_geometric_of_lt_one h0 h1)

/-- the basic exponential -/
noncomputable def E (t : ℝ) : ℂ := Complex.exp (2 * Real.pi * t * Complex.I)

lemma E_cont : Continuous E := by unfold E; fun_prop

lemma E_norm (t : ℝ) : ‖E t‖ = 1 := by
  have := circ_norm (zero_le_one : (0:ℝ) ≤ 1) t
  simpa [circ, E] using this

lemma E_conj (t : ℝ) : (starRingEnd ℂ) (E t) = Complex.exp (-(2 * Real.pi * t * Complex.I)) := by
  rw [E, ← Complex.exp_conj]; congr 1; simp [Complex.conj_ofNat]

lemma orth (m n : ℕ) :
    (∫ t in (0:ℝ)..1, E t ^ m * (starRingEnd ℂ) (E t) ^ n) = if m = n then 1 else 0 := by
  have h : ∀ t : ℝ, E t ^ m * (starRingEnd ℂ) (E t) ^ n
      = Complex.exp ((2 * Real.pi * Complex.I * ((m:ℂ) - n)) * t) := by
    intro t
    rw [E_conj, E, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; ring
  simp only [h]
  split_ifs with hmn
  · subst hmn; simp
  · have hne : (2 * Real.pi * Complex.I * ((m:ℂ) - n)) ≠ 0 := by
      have : (m:ℂ) - n ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hmn)
      have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [this, hpi, Complex.I_ne_zero]
    rw [integral_exp_mul_complex hne]
    have : Complex.exp ((2 * Real.pi * Complex.I * ((m:ℂ) - n)) * (1:ℝ)) = 1 := by
      rw [Complex.exp_eq_one_iff]
      exact ⟨(m:ℤ) - n, by push_cast; ring⟩
    rw [this]; simp

lemma parseval {a : ℕ → ℝ} (ha : Summable fun n => ‖a n‖) :
    (∫ t in (0:ℝ)..1, ‖∑' n, (a n : ℂ) * E t ^ n‖ ^ 2) = ∑' n, a n ^ 2 := by
  set F : ℝ → ℂ := fun t => ∑' n, (a n : ℂ) * E t ^ n with hF
  have hn : ∀ n t, ‖(a n : ℂ) * E t ^ n‖ = ‖a n‖ := by
    intro n t; rw [norm_mul, norm_pow, E_norm, one_pow, mul_one, Complex.norm_real]
  have hs : ∀ t, HasSum (fun n => (a n : ℂ) * E t ^ n) (F t) := fun t =>
    (Summable.of_norm (by simpa only [hn] using ha)).hasSum
  have hFc : Continuous F := continuous_tsum (fun n => by have := E_cont; fun_prop) ha
    (fun n t => (hn n t).le)
  have hEc := E_cont
  have hcc : Continuous (starRingEnd ℂ) := Complex.continuous_conj
  -- Fourier coefficients of `F`
  have hco : ∀ n, (∫ t in (0:ℝ)..1, F t * (starRingEnd ℂ) (E t) ^ n) = a n := by
    intro n
    have h := intervalIntegral.hasSum_integral_of_dominated_convergence
      (μ := MeasureTheory.volume) (a := (0:ℝ)) (b := 1)
      (F := fun m t => (a m : ℂ) * E t ^ m * (starRingEnd ℂ) (E t) ^ n)
      (f := fun t => F t * (starRingEnd ℂ) (E t) ^ n) (fun m _ => ‖a m‖)
      (fun m => (by fun_prop : Continuous fun t =>
        (a m : ℂ) * E t ^ m * (starRingEnd ℂ) (E t) ^ n).aestronglyMeasurable)
      (fun m => MeasureTheory.ae_of_all _ fun t _ => by
        rw [norm_mul, hn, norm_pow, RCLike.norm_conj, E_norm]; simp)
      (MeasureTheory.ae_of_all _ fun t _ => ha) (by simp)
      (MeasureTheory.ae_of_all _ fun t _ => (hs t).mul_right _)
    have h2 : (fun m => ∫ t in (0:ℝ)..1, (a m : ℂ) * E t ^ m * (starRingEnd ℂ) (E t) ^ n)
        = fun m => if m = n then (a n : ℂ) else 0 := by
      funext m
      simp only [mul_assoc]
      rw [intervalIntegral.integral_const_mul, orth]
      split_ifs with hmn <;> simp [hmn]
    rw [h2] at h
    exact h.unique (hasSum_ite_eq n _)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn
    hFc.continuousOn
  have h := intervalIntegral.hasSum_integral_of_dominated_convergence
      (μ := MeasureTheory.volume) (a := (0:ℝ)) (b := 1)
      (F := fun m t => F t * (starRingEnd ℂ) ((a m : ℂ) * E t ^ m))
      (f := fun t => F t * (starRingEnd ℂ) (F t)) (fun m _ => C * ‖a m‖)
      (fun m => (by fun_prop : Continuous fun t =>
        F t * (starRingEnd ℂ) ((a m : ℂ) * E t ^ m)).aestronglyMeasurable)
      (fun m => MeasureTheory.ae_of_all _ fun t ht => by
        rw [norm_mul, RCLike.norm_conj, hn]
        refine mul_le_mul_of_nonneg_right (hC t ?_) (norm_nonneg _)
        rw [uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩)
      (MeasureTheory.ae_of_all _ fun t _ => ha.mul_left C) (by simp)
      (MeasureTheory.ae_of_all _ fun t _ => (Complex.hasSum_conj'.2 (hs t)).mul_left _)
  have h2 : (fun m => ∫ t in (0:ℝ)..1, F t * (starRingEnd ℂ) ((a m : ℂ) * E t ^ m))
      = fun m => ((a m ^ 2 : ℝ) : ℂ) := by
    funext m
    have : ∀ t, F t * (starRingEnd ℂ) ((a m : ℂ) * E t ^ m)
        = (a m : ℂ) * (F t * (starRingEnd ℂ) (E t) ^ m) := by
      intro t; rw [map_mul, map_pow, Complex.conj_ofReal]; ring
    simp only [this]
    rw [intervalIntegral.integral_const_mul, hco]; push_cast; ring
  rw [h2] at h
  have h3 : (∫ t in (0:ℝ)..1, F t * (starRingEnd ℂ) (F t))
      = ((∫ t in (0:ℝ)..1, ‖F t‖ ^ 2 : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    congr 1; funext t
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h3] at h
  exact (Complex.hasSum_ofReal.1 h).tsum_eq.symm

lemma mean_ser (V : Set ℕ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    mean (setSeries V) r = (1 - r) * G V (r ^ 2) := by
  have hs : Summable fun n => ‖co V n * r ^ n‖ := by
    refine (G_summable V h0 h1).congr fun n => ?_
    rw [Real.norm_of_nonneg (mul_nonneg (co_nonneg V n) (by positivity))]
  rw [mean_eq]
  congr 1
  have h := parseval hs
  have h2 : ∀ t, setSeries V (circ r t) = ∑' n, ((co V n * r ^ n : ℝ) : ℂ) * E t ^ n := by
    intro t
    rw [ser_eq]; congr 1; funext n
    rw [show circ r t = r * E t from rfl, mul_pow]; push_cast; ring
  simp only [h2]
  rw [h, G]
  congr 1; funext n
  have : co V n ^ 2 = co V n := by unfold co; split_ifs <;> norm_num
  rw [mul_pow, this]; ring

lemma G_le (V : Set ℕ) {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : (1 - x) * G V x ≤ 1 := by
  have h : G V x ≤ (1 - x)⁻¹ := by
    rw [← tsum_geometric_of_lt_one h0 h1]
    exact (G_summable V h0 h1).tsum_le_tsum
      (fun n => mul_le_of_le_one_left (by positivity) (co_le V n)) (summable_geometric_of_lt_one h0 h1)
  have hx : 0 < 1 - x := by linarith
  calc (1 - x) * G V x ≤ (1 - x) * (1 - x)⁻¹ := mul_le_mul_of_nonneg_left h hx.le
    _ = 1 := mul_inv_cancel₀ hx.ne'

lemma mean_ser' (V : Set ℕ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r < 1) :
    mean (setSeries V) r = ((1 - r ^ 2) * G V (r ^ 2)) / (1 + r) := by
  rw [mean_ser V h0 h1, eq_div_iff (by positivity)]; ring

lemma ser_upper (V : Set ℕ) : setSeries V ∈ UpperFinite := by
  refine (upper_iff (ser_A V)).2 ⟨1, ?_⟩
  filter_upwards [near] with r hr
  rw [Rt, Real.sqrt_le_one, mean_ser' V hr.1.le hr.2]
  apply div_le_one_of_le₀ _ (by linarith [hr.1])
  linarith [G_le V (sq_nonneg r) (by nlinarith [hr.1, hr.2] : r ^ 2 < 1), hr.1]

/-- the Abel limit -/
def Abel (V : Set ℕ) (d : ℝ) : Prop := Tendsto (fun x => (1 - x) * G V x) (𝓝[<] 1) (𝓝 d)

lemma sq_lim : Tendsto (fun r : ℝ => r ^ 2) (𝓝[<] 1) (𝓝[<] 1) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have : Tendsto (fun r : ℝ => r ^ 2) (𝓝 1) (𝓝 (1 ^ 2)) := (continuous_pow 2).tendsto 1
    rw [one_pow] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [near] with r hr
    show r ^ 2 < 1
    nlinarith [hr.1, hr.2]

lemma sqrt_lim : Tendsto (fun r : ℝ => √r) (𝓝[<] 1) (𝓝[<] 1) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have : Tendsto (fun r : ℝ => √r) (𝓝 1) (𝓝 (√1)) := Real.continuous_sqrt.tendsto 1
    rw [Real.sqrt_one] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [near] with r hr
    exact (Real.sqrt_lt' one_pos).2 (by simpa using hr.2)

lemma add_lim : Tendsto (fun r : ℝ => 1 + r) (𝓝[<] 1) (𝓝 2) := by
  have : Tendsto (fun r : ℝ => 1 + r) (𝓝 1) (𝓝 (1 + 1)) :=
    (by fun_prop : Continuous fun r : ℝ => 1 + r).tendsto 1
  rw [one_add_one_eq_two] at this
  exact this.mono_left nhdsWithin_le_nhds

lemma mean_of_abel {V : Set ℕ} {d : ℝ} (h : Abel V d) :
    Tendsto (mean (setSeries V)) (𝓝[<] 1) (𝓝 (d / 2)) := by
  refine ((Tendsto.comp h sq_lim).div add_lim two_ne_zero).congr' ?_
  filter_upwards [near] with r hr
  exact (mean_ser' V hr.1.le hr.2).symm

lemma abel_of_mean {V : Set ℕ} {L : ℝ} (h : Tendsto (mean (setSeries V)) (𝓝[<] 1) (𝓝 L)) :
    Abel V (L * 2) := by
  refine (((h.mul add_lim)).comp sqrt_lim).congr' ?_
  filter_upwards [near] with x hx
  have h1 : √x < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using hx.2)
  simp only [Function.comp]
  rw [mean_ser' V (Real.sqrt_nonneg x) h1, Real.sq_sqrt hx.1.le,
    div_mul_cancel₀ _ (by positivity)]

/-! ### Density gives the Abel limit -/

/-- counting function -/
noncomputable def cnt (V : Set ℕ) (n : ℕ) : ℝ := ∑ k ∈ Finset.range n, co V k

lemma cnt_eq (V : Set ℕ) (n : ℕ) : ((V ∩ Set.Iio n).ncard : ℝ) = cnt V n := by
  classical
  have : V ∩ Set.Iio n = ((Finset.range n).filter (· ∈ V) : Finset ℕ) := by
    ext k; simp [and_comm]
  rw [this, Set.ncard_coe_finset, cnt]
  simp only [co, Finset.sum_boole]

lemma dens_iff (V : Set ℕ) (d : ℝ) :
    HasDensity V d ↔ Tendsto (fun n : ℕ => cnt V n / n) atTop (𝓝 d) := by
  simp only [HasDensity, cnt_eq]

lemma cnt_nonneg (V : Set ℕ) (n : ℕ) : 0 ≤ cnt V n := Finset.sum_nonneg fun k _ => co_nonneg V k
lemma cnt_le (V : Set ℕ) (n : ℕ) : cnt V n ≤ n := by
  calc cnt V n ≤ ∑ _k ∈ Finset.range n, (1:ℝ) := Finset.sum_le_sum fun k _ => co_le V k
    _ = n := by simp

lemma lin_summable {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : Summable fun n : ℕ => ((n:ℝ) + 1) * x ^ n := by
  have h := summable_pow_mul_geometric_of_norm_lt_one 1 (r := x) (by rwa [Real.norm_of_nonneg h0])
  simpa [add_mul] using h.add (summable_geometric_of_lt_one h0 h1)

lemma parts {s a : ℕ → ℝ} (hs0 : s 0 = 0) (hs : ∀ n, s (n + 1) = s n + a n) {x : ℝ}
    (hsum : Summable fun n => s (n + 1) * x ^ n) :
    (1 - x) * ∑' n, s (n + 1) * x ^ n = ∑' n, a n * x ^ n := by
  have h1 : HasSum (fun n => s (n + 1) * x ^ (n + 1)) (x * ∑' n, s (n + 1) * x ^ n) := by
    refine (hsum.hasSum.mul_left x).congr_fun ?_
    intro n; ring
  have h2 : HasSum (fun n => s n * x ^ n) (x * ∑' n, s (n + 1) * x ^ n) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa [hs0] using h1
  have h3 := hsum.hasSum.sub h2
  rw [sub_mul, one_mul, ← h3.tsum_eq]
  congr 1; funext n; rw [hs]; ring

lemma lin_sum {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) :
    (1 - x) * ((1 - x) * ∑' n : ℕ, ((n:ℝ) + 1) * x ^ n) = 1 := by
  have h := parts (s := fun n => (n:ℝ)) (a := fun _ => 1) (by simp) (by simp) (x := x)
    (by simpa using lin_summable h0 h1)
  push_cast at h
  rw [h]; simp only [one_mul]
  rw [tsum_geometric_of_lt_one h0 h1, mul_inv_cancel₀ (by linarith)]

lemma abel_of_dens {V : Set ℕ} {d : ℝ} (h : HasDensity V d) : Abel V d := by
  rw [dens_iff] at h
  rw [Abel, Metric.tendsto_nhds]
  intro e he
  -- a uniform bound for the error of the counting function
  obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 h (e / 2) (by positivity))
  set C : ℝ := (N + 1) * (1 + |d|) with hC
  have hC0 : 0 < C := by positivity
  have hb : ∀ n : ℕ, |cnt V (n + 1) - d * (n + 1)| ≤ C + e / 2 * (n + 1) := by
    intro n
    rcases le_total N (n + 1) with hn | hn
    · have h1 := (hN (n + 1) hn).le
      have hp : (0:ℝ) < (n:ℝ) + 1 := by positivity
      rw [Real.dist_eq] at h1
      push_cast at h1
      have h2 : cnt V (n + 1) - d * (n + 1) = (cnt V (n + 1) / (n + 1) - d) * (n + 1) := by
        field_simp
      rw [h2, abs_mul, abs_of_pos hp]
      nlinarith [mul_le_mul_of_nonneg_right h1 hp.le]
    · have hn' : (n:ℝ) + 1 ≤ N := by exact_mod_cast hn
      have h1 := cnt_le V (n + 1)
      have h2 := cnt_nonneg V (n + 1)
      push_cast at h1
      calc |cnt V (n + 1) - d * (n + 1)| ≤ |cnt V (n + 1)| + |d * (n + 1)| := abs_sub _ _
        _ = cnt V (n + 1) + |d| * (n + 1) := by
            rw [abs_of_nonneg h2, abs_mul, abs_of_pos (by positivity : (0:ℝ) < (n:ℝ) + 1)]
        _ ≤ C := by rw [hC]; nlinarith [abs_nonneg d]
        _ ≤ _ := by have : 0 ≤ e / 2 * ((n:ℝ) + 1) := by positivity
                    linarith
  have hlim : Tendsto (fun x : ℝ => (1 - x) * C) (𝓝[<] 1) (𝓝 0) := by
    have : Tendsto (fun x : ℝ => (1 - x) * C) (𝓝 1) (𝓝 ((1 - 1) * C)) :=
      (by fun_prop : Continuous fun x : ℝ => (1 - x) * C).tendsto 1
    rw [sub_self, zero_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  filter_upwards [near, hlim.eventually (gt_mem_nhds (by positivity : (0:ℝ) < e / 2))] with x hx hx2
  have hx0 : 0 < 1 - x := by linarith [hx.2]
  have hl := lin_summable hx.1.le hx.2
  have hg := summable_geometric_of_lt_one hx.1.le hx.2
  have hsc : Summable fun n => cnt V (n + 1) * x ^ n := by
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (cnt_nonneg _ _) (by positivity [hx.1]))
      (fun n => mul_le_mul_of_nonneg_right (cnt_le V (n + 1)) (pow_nonneg hx.1.le n)) ?_
    simpa using hl
  have h1 : G V x = (1 - x) * ∑' n, cnt V (n + 1) * x ^ n :=
    (parts (s := cnt V) (a := co V) (by simp [cnt])
      (fun n => by simp [cnt, Finset.sum_range_succ]) hsc).symm
  have h2 : (1 - x) * G V x - d
      = (1 - x) * ((1 - x) * ∑' n : ℕ, (cnt V (n + 1) - d * (n + 1)) * x ^ n) := by
    have h3 : (∑' n : ℕ, (cnt V (n + 1) - d * (n + 1)) * x ^ n)
        = (∑' n, cnt V (n + 1) * x ^ n) - d * ∑' n : ℕ, ((n:ℝ) + 1) * x ^ n := by
      rw [← tsum_mul_left, ← hsc.tsum_sub (hl.mul_left d)]
      congr 1; funext n; ring
    rw [h3, h1]
    linear_combination d * lin_sum hx.1.le hx.2
  have hbs : Summable fun n : ℕ => (C + e / 2 * (n + 1)) * x ^ n := by
    refine ((hg.mul_left C).add (hl.mul_left (e / 2))).congr fun n => ?_
    ring
  have h4 : |∑' n : ℕ, (cnt V (n + 1) - d * (n + 1)) * x ^ n|
      ≤ ∑' n : ℕ, (C + e / 2 * (n + 1)) * x ^ n := by
    rw [← Real.norm_eq_abs]
    refine tsum_of_norm_bounded hbs.hasSum fun n => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hx.1.le n)]
    exact mul_le_mul_of_nonneg_right (hb n) (pow_nonneg hx.1.le n)
  have h5 : (∑' n : ℕ, (C + e / 2 * (n + 1)) * x ^ n)
      = C * (1 - x)⁻¹ + e / 2 * ∑' n : ℕ, ((n:ℝ) + 1) * x ^ n := by
    rw [← tsum_geometric_of_lt_one hx.1.le hx.2, ← tsum_mul_left, ← tsum_mul_left,
      ← (hg.mul_left C).tsum_add (hl.mul_left (e / 2))]
    congr 1; funext n; ring
  rw [Real.dist_eq, h2, abs_mul, abs_mul, abs_of_pos hx0]
  calc (1 - x) * ((1 - x) * |∑' n : ℕ, (cnt V (n + 1) - d * (n + 1)) * x ^ n|)
      ≤ (1 - x) * ((1 - x) * (C * (1 - x)⁻¹ + e / 2 * ∑' n : ℕ, ((n:ℝ) + 1) * x ^ n)) := by
        rw [← h5]; gcongr
    _ = (1 - x) * C + e / 2 := by
        have : (1 - x) * (1 - x)⁻¹ = 1 := mul_inv_cancel₀ hx0.ne'
        linear_combination (1 - x) * C * this + e / 2 * lin_sum hx.1.le hx.2
    _ < e := by linarith

/-! ### Karamata's method: the Abel limit gives density -/

/-- weighted sums -/
noncomputable def Lw (V : Set ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ := (1 - x) * ∑' n, co V n * x ^ n * g (x ^ n)

lemma pow_mem {x : ℝ} (h0 : 0 < x) (h1 : x < 1) (n : ℕ) : x ^ n ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity, pow_le_one₀ h0.le h1.le⟩

lemma Lw_summable (V : Set ℕ) {g : ℝ → ℝ} {C : ℝ} (hg : ∀ t ∈ Icc (0:ℝ) 1, |g t| ≤ C) {x : ℝ}
    (h0 : 0 < x) (h1 : x < 1) : Summable fun n => co V n * x ^ n * g (x ^ n) := by
  refine Summable.of_norm_bounded ((G_summable V h0.le h1).mul_right C) fun n => ?_
  rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (co_nonneg V n) (by positivity)), Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hg _ (pow_mem h0 h1 n))
    (mul_nonneg (co_nonneg V n) (by positivity))

lemma cont_bdd {g : ℝ → ℝ} (hg : Continuous g) : ∃ C, ∀ t ∈ Icc (0:ℝ) 1, |g t| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_bound_of_continuousOn hg.continuousOn
  exact ⟨C, hC⟩

lemma Lw_diff (V : Set ℕ) {g h : ℝ → ℝ} (hg : Continuous g) (hh : Continuous h) {e : ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) 1, |g t - h t| ≤ e) {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    |Lw V g x - Lw V h x| ≤ e := by
  obtain ⟨C, hC⟩ := cont_bdd hg
  obtain ⟨D, hD⟩ := cont_bdd hh
  have hx : 0 < 1 - x := by linarith
  have he : 0 ≤ e := (abs_nonneg _).trans (hd 0 (by simp))
  have h2 : Lw V g x - Lw V h x = (1 - x) * ∑' n, co V n * x ^ n * (g (x ^ n) - h (x ^ n)) := by
    rw [Lw, Lw, ← mul_sub, ← (Lw_summable V hC h0 h1).tsum_sub (Lw_summable V hD h0 h1)]
    congr 2; funext n; ring
  have h3 : |∑' n, co V n * x ^ n * (g (x ^ n) - h (x ^ n))| ≤ G V x * e := by
    rw [← Real.norm_eq_abs]
    refine tsum_of_norm_bounded ((G_summable V h0.le h1).hasSum.mul_right e) fun n => ?_
    rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (co_nonneg V n) (by positivity)), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hd _ (pow_mem h0 h1 n))
      (mul_nonneg (co_nonneg V n) (by positivity))
  rw [h2, abs_mul, abs_of_pos hx]
  calc (1 - x) * |∑' n, co V n * x ^ n * (g (x ^ n) - h (x ^ n))| ≤ (1 - x) * (G V x * e) := by gcongr
    _ = ((1 - x) * G V x) * e := by ring
    _ ≤ 1 * e := by gcongr; exact G_le V h0.le h1
    _ = e := one_mul e

lemma pow_lim (k : ℕ) : Tendsto (fun x : ℝ => x ^ (k + 1)) (𝓝[<] 1) (𝓝[<] 1) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have : Tendsto (fun r : ℝ => r ^ (k + 1)) (𝓝 1) (𝓝 (1 ^ (k + 1))) :=
      (continuous_pow (k + 1)).tendsto 1
    rw [one_pow] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [near] with r hr
    exact pow_lt_one₀ hr.1.le hr.2 (by omega)

lemma ratio_lim (k : ℕ) :
    Tendsto (fun x : ℝ => (∑ i ∈ Finset.range (k + 1), x ^ i)⁻¹) (𝓝[<] 1) (𝓝 (((k:ℝ) + 1)⁻¹)) := by
  have h : Tendsto (fun x : ℝ => ∑ i ∈ Finset.range (k + 1), x ^ i) (𝓝 1)
      (𝓝 (∑ i ∈ Finset.range (k + 1), (1:ℝ) ^ i)) :=
    (by fun_prop : Continuous fun x : ℝ => ∑ i ∈ Finset.range (k + 1), x ^ i).tendsto 1
  have h2 : (∑ i ∈ Finset.range (k + 1), (1:ℝ) ^ i) = (k:ℝ) + 1 := by simp
  rw [h2] at h
  exact (h.mono_left nhdsWithin_le_nhds).inv₀ (by positivity)

lemma Lw_poly {V : Set ℕ} {d : ℝ} (h : Abel V d) (P : Polynomial ℝ) :
    Tendsto (Lw V fun t => P.eval t) (𝓝[<] 1) (𝓝 (d * ∫ t in (0:ℝ)..1, P.eval t)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    have hi : (∫ t in (0:ℝ)..1, (p + q).eval t)
        = (∫ t in (0:ℝ)..1, p.eval t) + ∫ t in (0:ℝ)..1, q.eval t := by
      simp only [Polynomial.eval_add]
      exact intervalIntegral.integral_add (p.continuous.intervalIntegrable _ _)
        (q.continuous.intervalIntegrable _ _)
    rw [hi, mul_add]
    refine (hp.add hq).congr' ?_
    filter_upwards [near] with x hx
    obtain ⟨C, hC⟩ := cont_bdd p.continuous
    obtain ⟨D, hD⟩ := cont_bdd q.continuous
    rw [Lw, Lw, Lw, ← mul_add,
      ← (Lw_summable V hC hx.1 hx.2).tsum_add (Lw_summable V hD hx.1 hx.2)]
    congr 2; funext n; rw [Polynomial.eval_add]; ring
  | monomial k c =>
    have hi : (∫ t in (0:ℝ)..1, (Polynomial.monomial k c).eval t) = c * ((k:ℝ) + 1)⁻¹ := by
      simp only [Polynomial.eval_monomial]
      rw [intervalIntegral.integral_const_mul, integral_pow]; simp
    rw [hi]
    have h1 := ((ratio_lim k).mul (h.comp (pow_lim k))).mul_const c
    rw [show ((k:ℝ) + 1)⁻¹ * d * c = d * (c * ((k:ℝ) + 1)⁻¹) by ring] at h1
    refine h1.congr' ?_
    filter_upwards [near] with x hx
    have hS : 0 < ∑ i ∈ Finset.range (k + 1), x ^ i :=
      Finset.sum_pos (fun i _ => pow_pos hx.1 i) (by simp)
    have hg : 1 - x ^ (k + 1) = (1 - x) * ∑ i ∈ Finset.range (k + 1), x ^ i := by
      have := geom_sum_mul x (k + 1); linarith
    have hG : (∑' n, co V n * x ^ n * (Polynomial.monomial k c).eval (x ^ n))
        = G V (x ^ (k + 1)) * c := by
      rw [G, ← tsum_mul_right]
      congr 1; funext n
      rw [Polynomial.eval_monomial, ← pow_mul, ← pow_mul]; ring
    simp only [Function.comp, Lw]
    rw [hG, hg]
    field_simp

lemma Lw_cont {V : Set ℕ} {d : ℝ} (h : Abel V d) {g : ℝ → ℝ} (hg : Continuous g) :
    Tendsto (Lw V g) (𝓝[<] 1) (𝓝 (d * ∫ t in (0:ℝ)..1, g t)) := by
  rw [Metric.tendsto_nhds]
  intro e he
  set η := e / (2 * (2 + |d|)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg.continuousOn η hη0
  have hI : |(∫ t in (0:ℝ)..1, P.eval t) - ∫ t in (0:ℝ)..1, g t| ≤ η := by
    rw [← intervalIntegral.integral_sub (P.continuous.intervalIntegrable _ _)
      (hg.intervalIntegrable _ _), ← Real.norm_eq_abs]
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0:ℝ)) (b := 1) (C := η)
      (f := fun t => P.eval t - g t) (fun t ht => by
        rw [uIoc_of_le zero_le_one] at ht
        exact (hP t ⟨ht.1.le, ht.2⟩).le)
    simpa using this
  filter_upwards [near, Metric.tendsto_nhds.1 (Lw_poly h P) η hη0] with x hx h1
  have h2 := Lw_diff V hg P.continuous (e := η)
    (fun t ht => by rw [abs_sub_comm]; exact (hP t ht).le) hx.1 hx.2
  have h3 : |d * (∫ t in (0:ℝ)..1, P.eval t) - d * ∫ t in (0:ℝ)..1, g t| ≤ |d| * η := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left hI (abs_nonneg d)
  rw [Real.dist_eq] at h1 ⊢
  have h4 : (2 + |d|) * η = e / 2 := by rw [hη]; field_simp
  calc |Lw V g x - d * ∫ t in (0:ℝ)..1, g t|
      ≤ |Lw V g x - Lw V (fun t => P.eval t) x|
        + |Lw V (fun t => P.eval t) x - d * ∫ t in (0:ℝ)..1, P.eval t|
        + |d * (∫ t in (0:ℝ)..1, P.eval t) - d * ∫ t in (0:ℝ)..1, g t| :=
        (abs_sub_le _ (d * ∫ t in (0:ℝ)..1, P.eval t) _).trans
          (add_le_add_left (abs_sub_le _ _ _) _)
    _ ≤ η + η + |d| * η := by gcongr
    _ = e / 2 := by rw [← h4]; ring
    _ < e := by linarith

/-- cut-off version of `1/t`: zero up to `u`, equal to `1/t` from `u+δ` on -/
noncomputable def cut (u δ t : ℝ) : ℝ := min 1 (max 0 ((t - u) / δ)) / max t u

lemma cut_cont {u δ : ℝ} (hu : 0 < u) : Continuous (cut u δ) := by
  unfold cut
  refine Continuous.div (by fun_prop) (by fun_prop) fun t => ?_
  exact (lt_of_lt_of_le hu (le_max_right t u)).ne'

lemma cut_nonneg {u δ : ℝ} (hu : 0 < u) (t : ℝ) : 0 ≤ cut u δ t :=
  div_nonneg (le_min zero_le_one (le_max_left _ _)) (hu.le.trans (le_max_right _ _))

lemma cut_zero {u δ t : ℝ} (hδ : 0 < δ) (h : t ≤ u) : cut u δ t = 0 := by
  have : (t - u) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
  simp [cut, max_eq_left this]

lemma cut_one {u δ t : ℝ} (hδ : 0 < δ) (h : u + δ ≤ t) : cut u δ t = t⁻¹ := by
  have h1 : 1 ≤ (t - u) / δ := by rw [le_div_iff₀ hδ]; linarith
  rw [cut, max_eq_right (zero_le_one.trans h1), min_eq_left h1, max_eq_left (by linarith), one_div]

lemma cut_le {u δ t : ℝ} (hu : 0 < u) (h : u ≤ t) : cut u δ t ≤ t⁻¹ := by
  rw [cut, max_eq_left h, ← one_div]
  exact div_le_div_of_nonneg_right (min_le_left _ _) (hu.le.trans h)

lemma cut_int_le {u δ : ℝ} (hu : 0 < u) (hu1 : u ≤ 1) (hδ : 0 < δ) :
    (∫ t in (0:ℝ)..1, cut u δ t) ≤ -Real.log u := by
  have hc := cut_cont (δ := δ) hu
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 u)
    (hc.intervalIntegrable u 1)]
  have h1 : (∫ t in (0:ℝ)..u, cut u δ t) = 0 := by
    rw [intervalIntegral.integral_congr (g := fun _ => (0:ℝ)) fun t ht => ?_]
    · simp
    · rw [uIcc_of_le hu.le] at ht; exact cut_zero hδ ht.2
  have h2 : (∫ t in u..1, cut u δ t) ≤ ∫ t in u..1, t⁻¹ := by
    apply intervalIntegral.integral_mono_on hu1 (hc.intervalIntegrable _ _)
    · apply intervalIntegral.intervalIntegrable_inv
      · intro t ht; rw [uIcc_of_le hu1] at ht; linarith [ht.1]
      · exact continuousOn_id
    · intro t ht; exact cut_le hu ht.1
  rw [integral_inv_of_pos hu one_pos, one_div, Real.log_inv] at h2
  linarith

lemma cut_int_ge {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ) (hu1 : u + δ ≤ 1) :
    -Real.log (u + δ) ≤ ∫ t in (0:ℝ)..1, cut u δ t := by
  have hc := cut_cont (δ := δ) hu
  have hp : 0 < u + δ := by linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 (u + δ))
    (hc.intervalIntegrable (u + δ) 1)]
  have h1 : 0 ≤ ∫ t in (0:ℝ)..(u + δ), cut u δ t :=
    intervalIntegral.integral_nonneg hp.le fun t _ => cut_nonneg hu t
  have h2 : (∫ t in (u + δ)..1, cut u δ t) = ∫ t in (u + δ)..1, t⁻¹ := by
    apply intervalIntegral.integral_congr
    intro t ht; rw [uIcc_of_le hu1] at ht; exact cut_one hδ ht.1
  rw [h2, integral_inv_of_pos hp one_pos, one_div, Real.log_inv]
  linarith

/-- the sampling points `e^{-1/N}` -/
noncomputable def pt (N : ℕ) : ℝ := Real.exp (-(1 / (N:ℝ)))

lemma exp_lt {y : ℝ} (h : y < 0) : Real.exp y < 1 := by
  rw [← Real.exp_zero]; exact Real.exp_lt_exp.2 h

lemma pt_lt {N : ℕ} (hN : 0 < N) : pt N < 1 := by
  have : (0:ℝ) < N := by exact_mod_cast hN
  exact exp_lt (by simpa using this)

lemma pt_lim0 : Tendsto (fun N : ℕ => -(1 / (N:ℝ))) atTop (𝓝 0) := by
  simpa using (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).neg

lemma pt_lim : Tendsto pt atTop (𝓝[<] 1) := by
  rw [tendsto_nhdsWithin_iff]
  constructor
  · have := (Real.continuous_exp.tendsto 0).comp pt_lim0
    rwa [Real.exp_zero] at this
  · filter_upwards [eventually_gt_atTop 0] with N hN using pt_lt hN

lemma pt_scale : Tendsto (fun N : ℕ => (N:ℝ) * (1 - pt N)) atTop (𝓝 1) := by
  have h := (Real.hasDerivAt_exp 0).tendsto_slope_zero
  rw [Real.exp_zero] at h
  have h2 : Tendsto (fun N : ℕ => -(1 / (N:ℝ))) atTop (𝓝[≠] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨pt_lim0, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with N hN
    have : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    simpa using this
  refine (h.comp h2).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [Function.comp, zero_add, smul_eq_mul, pt]
  field_simp
  ring

lemma pt_pow {N : ℕ} (_hN : 0 < N) (n : ℕ) : pt N ^ n = Real.exp (-((n:ℝ) / N)) := by
  rw [pt, ← Real.exp_nat_mul]; congr 1; ring

lemma cnt_sum (V : Set ℕ) (N : ℕ) :
    HasSum (fun n => if n < N + 1 then co V n else 0) (cnt V (N + 1)) := by
  have h : HasSum (fun n => if n < N + 1 then co V n else 0)
      (∑ n ∈ Finset.range (N + 1), if n < N + 1 then co V n else 0) :=
    hasSum_sum_of_ne_finset_zero fun n hn => if_neg (by simpa using hn)
  have h2 : (∑ n ∈ Finset.range (N + 1), if n < N + 1 then co V n else 0) = cnt V (N + 1) :=
    Finset.sum_congr rfl fun n hn => if_pos (Finset.mem_range.1 hn)
  rwa [h2] at h

lemma cnt_upper (V : Set ℕ) {u δ : ℝ} (hu : 0 < u) (hδ : 0 < δ) (h : u + δ ≤ Real.exp (-1))
    {N : ℕ} (hN : 0 < N) : (1 - pt N) * cnt V (N + 1) ≤ Lw V (cut u δ) (pt N) := by
  have h1 := pt_lt hN
  have h0 : 0 < pt N := Real.exp_pos _
  obtain ⟨C, hC⟩ := cont_bdd (cut_cont (δ := δ) hu)
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  refine hasSum_le (fun n => ?_) (cnt_sum V N) (Lw_summable V hC h0 h1).hasSum
  have hp : 0 < pt N ^ n := by positivity
  split_ifs with hn
  · have hx : u + δ ≤ pt N ^ n := by
      refine h.trans ?_
      rw [pt_pow hN]
      apply Real.exp_le_exp.2
      have hN' : (0:ℝ) < N := by exact_mod_cast hN
      have : (n:ℝ) / N ≤ 1 := by
        rw [div_le_one hN']; exact_mod_cast Nat.lt_succ_iff.1 hn
      linarith
    rw [cut_one hδ hx, mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
  · exact mul_nonneg (mul_nonneg (co_nonneg V n) hp.le) (cut_nonneg hu _)

lemma cnt_lower (V : Set ℕ) {δ : ℝ} (hδ : 0 < δ) {N : ℕ} (hN : 0 < N) :
    Lw V (cut (Real.exp (-1)) δ) (pt N) ≤ (1 - pt N) * cnt V (N + 1) := by
  have h1 := pt_lt hN
  have h0 : 0 < pt N := Real.exp_pos _
  have hu := Real.exp_pos (-1)
  obtain ⟨C, hC⟩ := cont_bdd (cut_cont (δ := δ) hu)
  refine mul_le_mul_of_nonneg_left ?_ (by linarith)
  refine hasSum_le (fun n => ?_) (Lw_summable V hC h0 h1).hasSum (cnt_sum V N)
  have hp : 0 < pt N ^ n := by positivity
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  split_ifs with hn
  · have hx : Real.exp (-1) ≤ pt N ^ n := by
      rw [pt_pow hN]
      apply Real.exp_le_exp.2
      have : (n:ℝ) / N ≤ 1 := by
        rw [div_le_one hN']; exact_mod_cast Nat.lt_succ_iff.1 hn
      linarith
    calc co V n * pt N ^ n * cut (Real.exp (-1)) δ (pt N ^ n)
        ≤ co V n * pt N ^ n * (pt N ^ n)⁻¹ :=
          mul_le_mul_of_nonneg_left (cut_le hu hx) (mul_nonneg (co_nonneg V n) hp.le)
      _ = co V n := by rw [mul_assoc, mul_inv_cancel₀ hp.ne', mul_one]
  · have hx : pt N ^ n ≤ Real.exp (-1) := by
      rw [pt_pow hN]
      apply Real.exp_le_exp.2
      have : 1 ≤ (n:ℝ) / N := by
        rw [le_div_iff₀ hN', one_mul]; exact_mod_cast (by omega : N ≤ n)
      linarith
    rw [cut_zero hδ hx, mul_zero]

lemma abel_nonneg {V : Set ℕ} {d : ℝ} (h : Abel V d) : 0 ≤ d := by
  refine ge_of_tendsto h ?_
  filter_upwards [near] with x hx
  exact mul_nonneg (by linarith [hx.2])
    (tsum_nonneg fun n => mul_nonneg (co_nonneg V n) (pow_nonneg hx.1.le n))

lemma log_near {e : ℝ} (he : 0 < e) : ∃ δ : ℝ, 0 < δ ∧ δ < Real.exp (-1) ∧
    Real.exp (-1) + δ ≤ 1 ∧ -Real.log (Real.exp (-1) - δ) < 1 + e ∧
    1 - e < -Real.log (Real.exp (-1) + δ) := by
  have hu := Real.exp_pos (-1)
  have hu1 : Real.exp (-1) < 1 := exp_lt (by norm_num)
  have hc : ContinuousAt Real.log (Real.exp (-1)) := Real.continuousAt_log hu.ne'
  obtain ⟨δ, hδ, h⟩ := Metric.continuousAt_iff.1 hc e he
  rw [Real.log_exp] at h
  refine ⟨min (δ / 2) (min (Real.exp (-1) / 2) (1 - Real.exp (-1))),
    lt_min (by positivity) (lt_min (by positivity) (by linarith)), ?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by linarith)
  · linarith [(min_le_right (δ / 2) (min (Real.exp (-1) / 2) (1 - Real.exp (-1)))).trans
      (min_le_right _ _)]
  all_goals
    set m := min (δ / 2) (min (Real.exp (-1) / 2) (1 - Real.exp (-1))) with hm
    have m0 : 0 < m := lt_min (by positivity) (lt_min (by positivity) (by linarith))
    have m1 : m < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · have := h (x := Real.exp (-1) - m) (by
      rw [Real.dist_eq, show Real.exp (-1) - m - Real.exp (-1) = -m by ring, abs_neg,
        abs_of_pos m0]; exact m1)
    rw [Real.dist_eq, abs_lt] at this; linarith [this.1]
  · have := h (x := Real.exp (-1) + m) (by
      rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos m0]; exact m1)
    rw [Real.dist_eq, abs_lt] at this; linarith [this.2]

lemma dens_of_abel {V : Set ℕ} {d : ℝ} (h : Abel V d) : HasDensity V d := by
  have hd := abel_nonneg h
  have key : Tendsto (fun N => (1 - pt N) * cnt V (N + 1)) atTop (𝓝 d) := by
    rw [Metric.tendsto_nhds]
    intro e he
    obtain ⟨δ, h0, h1, h2, h3, h4⟩ := log_near (e := e / (2 * (d + 1))) (by positivity)
    have hu : 0 < Real.exp (-1) - δ := by linarith
    have hu1 : Real.exp (-1) ≤ 1 := by linarith
    have a1 := (Lw_cont h (cut_cont (δ := δ) hu)).comp pt_lim
    have a2 := (Lw_cont h (cut_cont (δ := δ) (Real.exp_pos (-1)))).comp pt_lim
    have b1 := cut_int_le (δ := δ) hu (by linarith) h0
    have b2 := cut_int_ge (Real.exp_pos (-1)) h0 h2
    have c0 : d * (e / (2 * (d + 1))) ≤ e / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    have c1 := mul_le_mul_of_nonneg_left (b1.trans h3.le) hd
    have c2 := mul_le_mul_of_nonneg_left (h4.le.trans b2) hd
    filter_upwards [Metric.tendsto_nhds.1 a1 (e / 2) (by positivity),
      Metric.tendsto_nhds.1 a2 (e / 2) (by positivity), eventually_gt_atTop 0] with N e1 e2 hN
    rw [Real.dist_eq, abs_lt] at e1 e2 ⊢
    have f1 := cnt_upper V hu h0 (by linarith) hN
    have f2 := cnt_lower V h0 hN
    simp only [Function.comp] at e1 e2
    constructor <;> nlinarith [e1.1, e1.2, e2.1, e2.2]
  rw [dens_iff, ← tendsto_add_atTop_iff_nat 1]
  have h2 := (key.div pt_scale one_ne_zero).mul (tendsto_natCast_div_add_atTop (1:ℝ))
  rw [div_one, mul_one] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have h3 : 1 - pt N ≠ 0 := by linarith [pt_lt hN]
  simp only [Pi.div_apply]
  push_cast
  field_simp

lemma ser_H_iff (V : Set ℕ) : setSeries V ∈ H ↔ ∃ d : ℝ, HasDensity V d := by
  rw [H_eq]
  constructor
  · rintro ⟨_, L, hL⟩
    exact ⟨_, dens_of_abel (abel_of_mean hL)⟩
  · rintro ⟨d, hd⟩
    exact ⟨ser_A V, _, mean_of_abel (abel_of_dens hd)⟩

/-! ### A set without density -/

/-- the numbers whose binary logarithm is even -/
def Bad : Set ℕ := {n | Even (Nat.log 2 n)}

lemma cnt_bad (m : ℕ) : cnt Bad (2 ^ (m + 1)) = cnt Bad (2 ^ m) + if Even m then 2 ^ m else 0 := by
  have h : cnt Bad (2 ^ (m + 1)) = cnt Bad (2 ^ m) + ∑ k ∈ Finset.range (2 ^ m), co Bad (2 ^ m + k) := by
    rw [cnt, cnt, pow_succ, mul_two, Finset.sum_range_add]
  rw [h]; congr 1
  have hl : ∀ k ∈ Finset.range (2 ^ m), co Bad (2 ^ m + k) = if Even m then 1 else 0 := by
    intro k hk
    have hk' := Finset.mem_range.1 hk
    have : Nat.log 2 (2 ^ m + k) = m :=
      Nat.log_eq_of_pow_le_of_lt_pow (by omega) (by rw [pow_succ]; omega)
    simp only [co, Bad, mem_ofPred_eq, this]
  rw [Finset.sum_congr rfl hl]
  split_ifs <;> simp

lemma bad (d : ℝ) : ¬ HasDensity Bad d := by
  intro h
  rw [dens_iff] at h
  have h1 : Tendsto (fun m : ℕ => cnt Bad (2 ^ m) / (2:ℝ) ^ m) atTop (𝓝 d) := by
    have := h.comp (tendsto_pow_atTop_atTop_of_one_lt (one_lt_two : (1:ℕ) < 2))
    refine this.congr fun m => ?_
    simp
  have h2 : Tendsto (fun m : ℕ => if Even m then (1:ℝ) else 0) atTop (𝓝 (2 * d - d)) := by
    refine ((((tendsto_add_atTop_iff_nat 1).2 h1).const_mul 2).sub h1).congr fun m => ?_
    rw [cnt_bad, pow_succ]
    have : (2:ℝ) ^ m ≠ 0 := by positivity
    split_ifs <;> field_simp <;> ring
  have e1 : Tendsto (fun m : ℕ => 2 * m) atTop atTop := tendsto_id.const_mul_atTop' two_pos
  have h3 := h2.comp e1
  have h4 := h2.comp ((tendsto_add_atTop_nat 1).comp e1)
  have h3' : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 (2 * d - d)) := h3.congr fun m => by simp
  have h4' : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 (2 * d - d)) := h4.congr fun m => by simp
  exact one_ne_zero (tendsto_nhds_unique
    (tendsto_const_nhds.congr' (EventuallyEq.refl _ _) : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1))
    h3' |>.trans (tendsto_nhds_unique h4' tendsto_const_nhds))

/-! ### Density zero changes and truncations -/

lemma dens_symm {V W : Set ℕ} {d : ℝ} (hV : HasDensity V d) (h : HasDensity (symmDiff V W) 0) :
    HasDensity W d := by
  rw [dens_iff] at *
  have hc : ∀ n, |cnt W n - cnt V n| ≤ cnt (symmDiff V W) n := by
    intro n
    rw [cnt, cnt, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
    by_cases h1 : k ∈ V <;> by_cases h2 : k ∈ W <;> simp [co, Set.mem_symmDiff, h1, h2]
  have h0 : Tendsto (fun n : ℕ => cnt W n / n - cnt V n / n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n => ?_) h
    rw [← sub_div, norm_div, Real.norm_eq_abs, Real.norm_natCast]
    exact div_le_div_of_nonneg_right (hc n) (Nat.cast_nonneg n)
  simpa using h0.add hV

lemma dens_empty : HasDensity ∅ 0 := by
  rw [dens_iff]; simp [cnt, co]

lemma dens_trunc (V : Set ℕ) (m : ℕ) : HasDensity (V ∩ Set.Iio m) 0 := by
  rw [dens_iff]
  refine squeeze_zero (fun n => div_nonneg (cnt_nonneg _ _) (Nat.cast_nonneg n)) (fun n => ?_)
    (tendsto_const_div_atTop_nhds_zero_nat (m:ℝ))
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  rw [← cnt_eq]
  have : (V ∩ Set.Iio m ∩ Set.Iio n).ncard ≤ (Set.Iio m).ncard :=
    Set.ncard_le_ncard (fun k hk => hk.1.2) (Set.finite_Iio m)
  have h2 : (Set.Iio m).ncard = m := by simp [Set.ncard_eq_toFinset_card']
  rw [h2] at this
  exact_mod_cast this

lemma digital_dense : CompactDense (H ∩ Digital) Digital := by
  rintro _ ⟨V, rfl⟩ K hK hc e he
  obtain ⟨R, h0, h1, hR⟩ := inside hK hc
  have hlim : Tendsto (fun m : ℕ => R ^ m * (1 - R)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0.le h1).mul_const ((1 - R)⁻¹)
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds he)).exists
  refine ⟨setSeries (V ∩ Set.Iio m), ⟨(ser_H_iff _).2 ⟨0, dens_trunc V m⟩, ⟨_, rfl⟩⟩, ?_⟩
  intro z hz
  have hz1 : ‖z‖ < 1 := (hR z hz).trans h1
  have hs : ∀ W : Set ℕ, Summable fun n => (co W n : ℂ) * z ^ n := fun W =>
    Summable.of_norm_bounded (summable_geometric_of_lt_one (norm_nonneg z) hz1) (term_le W z)
  have hg := summable_geometric_of_lt_one h0.le h1
  have hb : HasSum (fun n => if n < m then 0 else R ^ n) (R ^ m * (1 - R)⁻¹) := by
    rw [← hasSum_nat_add_iff' m]
    have h2 : (∑ i ∈ Finset.range m, if i < m then (0:ℝ) else R ^ i) = 0 :=
      Finset.sum_eq_zero fun i hi => if_pos (Finset.mem_range.1 hi)
    rw [h2, sub_zero]
    refine ((hasSum_geometric_of_lt_one h0.le h1).mul_left (R ^ m)).congr_fun fun n => ?_
    rw [if_neg (by omega), pow_add, mul_comm]
  rw [ser_eq, ser_eq, ← (hs _).tsum_sub (hs _)]
  refine lt_of_le_of_lt (tsum_of_norm_bounded hb fun n => ?_) hm
  split_ifs with hn
  · have : co (V ∩ Set.Iio m) n = co V n := by
      by_cases h : n ∈ V <;> simp [co, hn, h]
    rw [this]; simp
  · have : co (V ∩ Set.Iio m) n = 0 := by simp [co, hn]
    rw [this]
    simp only [Complex.ofReal_zero, zero_mul, sub_zero]
    exact (term_le V z n).trans (pow_le_pow_left₀ (norm_nonneg z) (hR z hz).le n)

/-! ### The witness `1/(1-z)²` (bound taken from the proof of the parent edition) -/

lemma aux_bound (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    (1 - r) / (2 * Real.pi) * (1 / (16 * (1 - r) ^ 4)) ≤
      ∫ t in (0:ℝ)..1,
        ‖(1 : ℂ) / (1 - r * Complex.exp (2 * Real.pi * t * Complex.I)) ^ 2‖ ^ 2 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hs : 0 < 1 - r := by linarith
  have hnorm : ∀ t : ℝ, ‖(r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)‖ = r := by
    intro t
    have : (2 * (Real.pi : ℂ) * t * Complex.I) = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [norm_mul, this, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr0.le]
  have hne : ∀ t : ℝ, (1 - (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)) ^ 2 ≠ 0 := by
    intro t
    apply pow_ne_zero
    intro h
    have h1 : (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I) = 1 := by
      linear_combination -h
    have h2 := hnorm t
    rw [h1, norm_one] at h2
    linarith
  have hcont : Continuous (fun t : ℝ =>
      ‖(1 : ℂ) / (1 - r * Complex.exp (2 * Real.pi * t * Complex.I)) ^ 2‖ ^ 2) := by
    apply Continuous.pow
    apply Continuous.norm
    exact Continuous.div continuous_const (by fun_prop) hne
  set g : ℝ → ℝ := fun t : ℝ =>
      ‖(1 : ℂ) / (1 - r * Complex.exp (2 * Real.pi * t * Complex.I)) ^ 2‖ ^ 2 with hg
  set δ : ℝ := (1 - r) / (2 * Real.pi) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (by positivity)]
    linarith
  have hsplit : (∫ t in (0:ℝ)..1, g t) = (∫ t in (0:ℝ)..δ, g t) + ∫ t in δ..1, g t :=
    (intervalIntegral.integral_add_adjacent_intervals (hcont.intervalIntegrable _ _)
      (hcont.intervalIntegrable _ _)).symm
  have hnn : 0 ≤ ∫ t in δ..1, g t :=
    intervalIntegral.integral_nonneg hδ1 (fun t _ => by positivity)
  have hpt : ∀ t ∈ Set.Icc (0:ℝ) δ, 1 / (16 * (1 - r) ^ 4) ≤ g t := by
    intro t ht
    have ht2 : 2 * Real.pi * t ≤ 1 - r := by
      have := ht.2
      rw [hδ, le_div_iff₀ (by positivity)] at this
      linarith
    have ht0 : 0 ≤ 2 * Real.pi * t := by have := ht.1; positivity
    have hexp : ‖Complex.exp (2 * Real.pi * t * Complex.I) - 1‖ ≤ 2 * Real.pi * t := by
      have h := @Real.norm_exp_I_mul_ofReal_sub_one_le (2 * Real.pi * t)
      rw [Real.norm_of_nonneg ht0] at h
      have e : (2 * (Real.pi : ℂ) * t * Complex.I) = Complex.I * ((2 * Real.pi * t : ℝ) : ℂ) := by
        push_cast; ring
      rw [e]
      exact h
    have hb : ‖1 - (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)‖ ≤ 2 * (1 - r) := by
      have e : 1 - (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)
          = ((1 - r : ℝ) : ℂ) - r * (Complex.exp (2 * Real.pi * t * Complex.I) - 1) := by
        push_cast; ring
      rw [e]
      calc ‖((1 - r : ℝ) : ℂ) - r * (Complex.exp (2 * Real.pi * t * Complex.I) - 1)‖
          ≤ ‖((1 - r : ℝ) : ℂ)‖ + ‖(r : ℂ) * (Complex.exp (2 * Real.pi * t * Complex.I) - 1)‖ :=
            norm_sub_le _ _
        _ = (1 - r) + r * ‖Complex.exp (2 * Real.pi * t * Complex.I) - 1‖ := by
            rw [Complex.norm_real, Real.norm_of_nonneg hs.le, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg hr0.le]
        _ ≤ (1 - r) + 1 * (2 * Real.pi * t) := by
            have := norm_nonneg (Complex.exp (2 * Real.pi * t * Complex.I) - 1)
            nlinarith
        _ ≤ 2 * (1 - r) := by linarith
    have hpos : 0 < ‖1 - (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)‖ := by
      rw [norm_pos_iff]
      intro h
      exact hne t (by rw [h]; ring)
    have hval : g t = 1 / ‖1 - (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)‖ ^ 4 := by
      simp only [hg, norm_div, norm_one, norm_pow, div_pow, one_pow]
      rw [← pow_mul]
    rw [hval]
    apply one_div_le_one_div_of_le (by positivity)
    calc ‖1 - (r : ℂ) * Complex.exp (2 * Real.pi * t * Complex.I)‖ ^ 4
        ≤ (2 * (1 - r)) ^ 4 := pow_le_pow_left₀ hpos.le hb 4
      _ = 16 * (1 - r) ^ 4 := by ring
  have hlow : δ * (1 / (16 * (1 - r) ^ 4)) ≤ ∫ t in (0:ℝ)..δ, g t := by
    have hi1 : IntervalIntegrable (fun _ : ℝ => 1 / (16 * (1 - r) ^ 4)) MeasureTheory.volume 0 δ :=
      continuous_const.intervalIntegrable _ _
    have hi2 : IntervalIntegrable g MeasureTheory.volume 0 δ := hcont.intervalIntegrable _ _
    have h := intervalIntegral.integral_mono_on hδ0.le hi1 hi2 hpt
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h
    exact h
  rw [hsplit]
  linarith

lemma wit : (fun z : ℂ => 1 / (1 - z) ^ 2) ∈ A ∧
    Tendsto (mean fun z : ℂ => 1 / (1 - z) ^ 2) (𝓝[<] 1) atTop := by
  refine ⟨?_, ?_⟩
  · intro z hz
    have hz1 : ‖z‖ < 1 := by simpa using hz
    have hne : (1 - z) ^ 2 ≠ 0 := by
      apply pow_ne_zero
      intro h
      have : z = 1 := by linear_combination -h
      rw [this, norm_one] at hz1
      exact lt_irrefl _ hz1
    apply DifferentiableAt.differentiableWithinAt
    exact DifferentiableAt.div (differentiableAt_const _) (by fun_prop) hne
  · have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
    have h1 : Tendsto (fun r : ℝ => 1 - r) (𝓝[<] 1) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      constructor
      · have : Tendsto (fun r : ℝ => 1 - r) (𝓝 1) (𝓝 0) := by
          have h : Tendsto (fun r : ℝ => 1 - r) (𝓝 1) (𝓝 (1 - 1)) :=
            (by fun_prop : Continuous fun r : ℝ => 1 - r).tendsto 1
          rwa [sub_self] at h
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with r hr
        simpa using hr
    have h2 : Tendsto (fun r : ℝ => (1 - r)⁻¹) (𝓝[<] 1) atTop :=
      tendsto_inv_nhdsGT_zero.comp h1
    have h3 : Tendsto (fun r : ℝ => (1 / (32 * Real.pi)) * (1 - r)⁻¹) (𝓝[<] 1) atTop :=
      Tendsto.const_mul_atTop (by positivity) h2
    refine tendsto_atTop_mono' _ ?_ h3
    filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ) < 1)] with r hr
    have hs : 0 < 1 - r := by linarith [hr.2]
    have hb := aux_bound r hr.1 hr.2
    have hmul := mul_le_mul_of_nonneg_left hb hs.le
    refine le_trans ?_ hmul
    rw [show (1 - r) * ((1 - r) / (2 * Real.pi) * (1 / (16 * (1 - r) ^ 4)))
        = (1 / (32 * Real.pi)) * ((1 - r)⁻¹ * (1 - r)⁻¹) by field_simp; ring]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hinv : 1 ≤ (1 - r)⁻¹ := by
      rw [one_le_inv₀ hs]
      linarith [hr.1]
    nlinarith [inv_pos.mpr hs]

end HD339798

theorem OMA.solution : type_of% @OMA.S_mo_339798_c2.main := by
  obtain ⟨hwA, hw⟩ := HD339798.wit
  have hfar := fun g hg => HD339798.far hwA hw (g := g) hg
  have hbad : OMA.S_mo_339798_c2.setSeries HD339798.Bad ∉ OMA.S_mo_339798_c2.H := fun h => by
    obtain ⟨d, hd⟩ := (HD339798.ser_H_iff _).1 h
    exact HD339798.bad d hd
  have hdense : OMA.S_mo_339798_c2.CompactDense OMA.S_mo_339798_c2.H OMA.S_mo_339798_c2.A :=
    HD339798.compact_dense
  refine ⟨⟨HD339798.H_eq, fun f hf g hg h => HD339798.H_class hf hg h⟩,
    ⟨_, hwA, fun h => ?_, fun h hh => hfar h (HD339798.H_upper hh)⟩, ⟨fun h => ?_, hdense⟩,
    ⟨?_, HD339798.ser_H_iff, fun V d h => HD339798.mean_of_abel (HD339798.abel_of_dens h),
      ⟨_, ⟨_, rfl⟩, hbad⟩, fun h => ?_, HD339798.digital_dense⟩,
    fun V d hV => ⟨⟨V, ?_, (HD339798.ser_H_iff V).2 ⟨d, hV⟩⟩,
      fun W hW => (HD339798.ser_H_iff W).2 ⟨d, HD339798.dens_symm hV hW⟩⟩,
    fun f hf h => HD339798.upper_closed hf h, ⟨_, hwA, hfar⟩, ?_, ?_⟩
  · have h1 := hfar _ (HD339798.H_upper h)
    have h2 : OMA.S_mo_339798_c2.gap (fun z : ℂ => 1 / (1 - z) ^ 2) (fun z : ℂ => 1 / (1 - z) ^ 2)
        ≤ ENNReal.ofReal 0 := HD339798.gap_le_of_ev (Filter.Eventually.of_forall fun r => by
      simp [HD339798.Rt, OMA.S_mo_339798_c2.mean])
    rw [h1] at h2
    simp at h2
  · obtain ⟨g, hg, h1⟩ := h _ hwA 1 one_pos
    rw [hfar g (HD339798.H_upper hg)] at h1
    exact absurd h1 (by simp)
  · rintro _ ⟨V, rfl⟩; exact HD339798.ser_A V
  · refine hbad ⟨HD339798.ser_A _, fun e he => ?_⟩
    obtain ⟨g, hg, h1⟩ := h _ ⟨_, rfl⟩ e he
    exact ⟨g, HD339798.H_eq ▸ hg, h1⟩
  · rw [symmDiff_self]; exact HD339798.dens_empty
  · intro f hf K hK hc e he
    obtain ⟨g, hg, h1⟩ := hdense f hf K hK hc e he
    exact ⟨g, HD339798.H_upper hg, h1⟩
  · rintro _ ⟨V, rfl⟩; exact HD339798.ser_upper V

