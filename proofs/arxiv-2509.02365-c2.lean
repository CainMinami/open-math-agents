import OMAStatements.S_arxiv_2509_02365_c2
import Mathlib

/-!
Proof of arxiv-2509.02365-c2. Source of the argument: C. McPhail-Snyder, A quantization of the SL₂(ℂ) Chern-Simons
invariant of tangle exteriors, https://arxiv.org/abs/2509.02365, Section 6, Example: Hopf links. The state sum is
reduced with the inversion relation of the quantum dilogarithm to sums of roots of unity. The recurrence and the
inversion relation, which the source quotes from Faddeev, are proved here from the closed form: both sides have the
same logarithmic derivative on vertical strips, and the quantum dilogarithm is continuous from the left at the cuts.
-/

namespace OMA.S_arxiv_2509_02365_c2

open Complex Finset

open Complex Finset

lemma e_add (x y : ℂ) : e (x + y) = e x * e y := by
  unfold e; rw [← Complex.exp_add]; ring_nf
lemma e_ne (x : ℂ) : e x ≠ 0 := Complex.exp_ne_zero _
lemma e_zero : e 0 = 1 := by simp [e]
lemma e_neg (x : ℂ) : e (-x) = (e x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← e_add]; simp [e_zero]
lemma e_sub (x y : ℂ) : e (x - y) = e x / e y := by
  rw [sub_eq_add_neg, e_add, e_neg, div_eq_mul_inv]
lemma e_eq_one_iff (x : ℂ) : e x = 1 ↔ ∃ n : ℤ, x = n := by
  unfold e
  rw [Complex.exp_eq_one_iff]
  have h : (2 * (Real.pi : ℂ) * I) ≠ 0 := Complex.two_pi_I_ne_zero
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, mul_left_cancel₀ h ?_⟩
    rw [hn]; ring
  · rintro ⟨n, rfl⟩
    exact ⟨n, by ring⟩
lemma e_int (n : ℤ) : e n = 1 := (e_eq_one_iff _).2 ⟨n, rfl⟩
lemma e_nat (n : ℕ) : e n = 1 := by simpa using e_int n
lemma e_one : e 1 = 1 := by simpa using e_int 1
lemma e_add_one (x : ℂ) : e (x + 1) = e x := by rw [e_add, e_one, mul_one]
lemma e_surj (b : ℂ) (hb : b ≠ 0) : ∃ x, e x = b := by
  refine ⟨Complex.log b / (2 * Real.pi * I), ?_⟩
  unfold e
  rw [mul_div_cancel₀ _ Complex.two_pi_I_ne_zero, Complex.exp_log hb]
lemma norm_e (x : ℂ) : ‖e x‖ = Real.exp (-(2 * Real.pi * x.im)) := by
  unfold e
  rw [Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]
lemma e_add_int (x : ℂ) (n : ℤ) : e (x + n) = e x := by rw [e_add, e_int, mul_one]

lemma om_add (N : ℕ) (x y : ℂ) : om N (x + y) = om N x * om N y := by
  unfold om; rw [add_div, e_add]
lemma om_ne (N : ℕ) (x : ℂ) : om N x ≠ 0 := e_ne _
lemma om_zero (N : ℕ) : om N 0 = 1 := by simp [om, e_zero]
lemma om_neg (N : ℕ) (x : ℂ) : om N (-x) = (om N x)⁻¹ := by
  unfold om; rw [neg_div, e_neg]
lemma om_sub (N : ℕ) (x y : ℂ) : om N (x - y) = om N x / om N y := by
  rw [sub_eq_add_neg, om_add, om_neg, div_eq_mul_inv]
lemma om_N_mul {N : ℕ} (hN : N ≠ 0) (x : ℂ) : om N (N * x) = e x := by
  unfold om; rw [mul_div_cancel_left₀]; exact_mod_cast hN
lemma om_N_int {N : ℕ} (hN : N ≠ 0) (n : ℤ) : om N (N * n) = 1 := by
  rw [om_N_mul hN, e_int]
lemma om_add_N_int {N : ℕ} (hN : N ≠ 0) (x : ℂ) (n : ℤ) : om N (x + N * n) = om N x := by
  rw [om_add, om_N_int hN, mul_one]
lemma om_pow {N : ℕ} (x : ℂ) (k : ℕ) : om N x ^ k = om N (k * x) := by
  induction k with
  | zero => simp [om_zero]
  | succ k ih => rw [pow_succ, ih, ← om_add]; congr 1; push_cast; ring
lemma om_pow_N {N : ℕ} (hN : N ≠ 0) (x : ℂ) : om N x ^ N = e x := by
  rw [om_pow, om_N_mul hN]
lemma om_ne_one {N : ℕ} (hN : N ≠ 0) {x : ℂ} (h : e x ≠ 1) : om N x ≠ 1 := by
  intro h1; apply h; rw [← om_pow_N hN, h1, one_pow]
lemma e_add_nat (x : ℂ) (n : ℕ) : e (x + n) = e x := by simpa using e_add_int x n
lemma om_int_eq_one_iff {N : ℕ} (hN : N ≠ 0) (m : ℤ) : om N m = 1 ↔ (N : ℤ) ∣ m := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  unfold om
  rw [e_eq_one_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [div_eq_iff hN'] at hn
    have : (m : ℂ) = ((N * n : ℤ) : ℂ) := by rw [hn]; push_cast; ring
    exact_mod_cast this
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; field_simp⟩

lemma geom_om {N : ℕ} (hN : N ≠ 0) {x : ℂ} (h : e x ≠ 1) :
    ∑ s ∈ range N, om N (s * x) = (1 - e x) / (1 - om N x) := by
  have h1 : 1 - om N x ≠ 0 := sub_ne_zero.2 (om_ne_one hN h).symm
  rw [eq_div_iff h1, ← om_pow_N hN]
  simp_rw [← om_pow]
  exact geom_sum_mul_neg _ _

lemma root_sum {N : ℕ} (hN : N ≠ 0) (m : ℤ) :
    ∑ k ∈ range N, om N (m * k) = if (N : ℤ) ∣ m then (N : ℂ) else 0 := by
  have h0 : ∀ k : ℕ, om N (m * k) = om N m ^ k := fun k => by rw [om_pow, mul_comm]
  simp_rw [h0]
  split_ifs with h
  · rw [(om_int_eq_one_iff hN m).2 h]; simp
  · have h1 : om N m ≠ 1 := fun h' => h ((om_int_eq_one_iff hN m).1 h')
    rw [geom_sum_eq h1, om_pow_N hN, e_int]; simp

/-- decomposition of `N / (1 - ω^(Nx))` into simple fractions -/
lemma PF {N : ℕ} (hN : N ≠ 0) {x : ℂ} (h : e x ≠ 1) :
    ∑ k ∈ range N, 1 / (1 - om N (x + k)) = N / (1 - e x) := by
  have h1 : 1 - e x ≠ 0 := sub_ne_zero.2 h.symm
  have h2 : ∀ k ∈ range N, 1 / (1 - om N (x + k)) =
      (∑ s ∈ range N, om N (s * (x + k))) / (1 - e x) := by
    intro k _
    have h3 : e (x + k) ≠ 1 := by rwa [e_add_nat]
    have h4 : 1 - om N (x + k) ≠ 0 := sub_ne_zero.2 (om_ne_one hN h3).symm
    rw [geom_om hN h3, e_add_nat]
    field_simp
  rw [sum_congr rfl h2, ← sum_div, sum_comm]
  congr 1
  have h5 : ∀ s ∈ range N, ∑ k ∈ range N, om N (s * (x + k)) = if s = 0 then (N : ℂ) else 0 := by
    intro s hs
    have : ∀ k ∈ range N, om N (s * (x + k)) = om N (s * x) * om N ((s : ℤ) * k) := by
      intro k _
      rw [← om_add]; congr 1; push_cast; ring
    rw [sum_congr rfl this, ← mul_sum, root_sum hN]
    by_cases h0 : s = 0
    · simp [h0, om_zero]
    · have : ¬ ((N : ℤ) ∣ (s : ℤ)) := by
        intro hd
        have := Int.natCast_dvd_natCast.1 hd
        exact h0 (Nat.eq_zero_of_dvd_of_lt this (mem_range.1 hs))
      simp [h0, this]
  rw [sum_congr rfl h5, sum_ite_eq' (range N) 0]
  simp [Nat.pos_of_ne_zero hN]

lemma hasDerivAt_e (x : ℂ) : HasDerivAt e (2 * Real.pi * I * e x) x := by
  unfold e
  have := ((hasDerivAt_id x).const_mul (2 * (Real.pi : ℂ) * I)).cexp
  simpa [mul_comm] using this
lemma hasDerivAt_om (N : ℕ) (x : ℂ) : HasDerivAt (om N) (2 * Real.pi * I / N * om N x) x := by
  unfold om
  have := (hasDerivAt_e (x / N)).comp x ((hasDerivAt_id x).div_const (N : ℂ))
  exact this.congr_deriv (by ring)

open MeasureTheory Filter Topology in
lemma logF_bound (z : ℂ) (t : ℝ) (ht : t ∈ Set.Ioc (0:ℝ) 1) (h1 : 1 - t * ‖z‖ ≠ 0) :
    ‖Complex.log (1 - t * z) / t‖ ≤
      3 / 2 * ‖z‖ + 2 * ‖z‖ * (|Real.log (1 - t * ‖z‖)| + Real.log (1 + ‖z‖) + Real.pi) := by
  obtain ⟨ht0, ht1⟩ := ht
  have hr : 0 ≤ ‖z‖ := norm_nonneg z
  have hlog : 0 ≤ Real.log (1 + ‖z‖) := Real.log_nonneg (by linarith)
  have hpi := Real.pi_pos
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le]
  have hntz : ‖(t : ℂ) * z‖ = t * ‖z‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
  rcases le_or_gt (t * ‖z‖) (1 / 2) with h | h
  · have h2 : ‖Complex.log (1 + -(t * z))‖ ≤ 3 / 2 * ‖-((t : ℂ) * z)‖ :=
      Complex.norm_log_one_add_half_le_self (by rw [norm_neg, hntz]; exact h)
    rw [norm_neg, hntz, ← sub_eq_add_neg] at h2
    have h3 : ‖Complex.log (1 - t * z)‖ / t ≤ 3 / 2 * ‖z‖ := by
      rw [div_le_iff₀ ht0]; linarith
    have : 0 ≤ 2 * ‖z‖ * (|Real.log (1 - t * ‖z‖)| + Real.log (1 + ‖z‖) + Real.pi) := by positivity
    linarith
  · have hw1 : |1 - t * ‖z‖| ≤ ‖1 - (t : ℂ) * z‖ := by
      have := abs_norm_sub_norm_le (1 : ℂ) ((t : ℂ) * z)
      rwa [norm_one, hntz] at this
    have hw2 : ‖1 - (t : ℂ) * z‖ ≤ 1 + ‖z‖ := by
      have := norm_sub_le (1 : ℂ) ((t : ℂ) * z)
      rw [norm_one, hntz] at this
      nlinarith
    have hpos : 0 < |1 - t * ‖z‖| := abs_pos.2 h1
    have hl1 : Real.log |1 - t * ‖z‖| ≤ Real.log ‖1 - (t : ℂ) * z‖ := Real.log_le_log hpos hw1
    have hl2 : Real.log ‖1 - (t : ℂ) * z‖ ≤ Real.log (1 + ‖z‖) :=
      Real.log_le_log (hpos.trans_le hw1) hw2
    rw [Real.log_abs] at hl1
    have h3 : ‖Complex.log (1 - t * z)‖ ≤
        |Real.log (1 - t * ‖z‖)| + Real.log (1 + ‖z‖) + Real.pi := by
      have h4 := Complex.norm_le_abs_re_add_abs_im (Complex.log (1 - t * z))
      have h5 := Complex.abs_arg_le_pi (1 - t * z)
      rw [Complex.log_re, Complex.log_im] at h4
      have h6 : |Real.log ‖1 - (t : ℂ) * z‖| ≤ |Real.log (1 - t * ‖z‖)| + Real.log (1 + ‖z‖) := by
        rw [abs_le]
        constructor
        · have := neg_abs_le (Real.log (1 - t * ‖z‖)); linarith
        · have := abs_nonneg (Real.log (1 - t * ‖z‖)); linarith
      linarith
    have h7 : ‖Complex.log (1 - t * z)‖ / t ≤
        2 * ‖z‖ * (|Real.log (1 - t * ‖z‖)| + Real.log (1 + ‖z‖) + Real.pi) := by
      rw [div_le_iff₀ ht0]
      have h8 : 0 ≤ |Real.log (1 - t * ‖z‖)| + Real.log (1 + ‖z‖) + Real.pi := by positivity
      nlinarith
    have : 0 ≤ 3 / 2 * ‖z‖ := by positivity
    linarith

lemma bound_int (r : ℝ) : IntervalIntegrable
    (fun t : ℝ => 3 / 2 * r + 2 * r * (|Real.log (1 - t * r)| + Real.log (1 + r) + Real.pi))
    MeasureTheory.volume 0 1 := by
  have h : IntervalIntegrable (fun t : ℝ => Real.log (1 - t * r)) MeasureTheory.volume 0 1 := by
    have := MeromorphicOn.intervalIntegrable_log_norm (f := fun t : ℝ => 1 - t * r) (a := 0) (b := 1)
      (by intro x _; fun_prop)
    simpa [Real.norm_eq_abs, Real.log_abs] using this
  exact (intervalIntegrable_const).add ((((h.abs).add intervalIntegrable_const).add
    intervalIntegrable_const).const_mul _)

open MeasureTheory in
lemma ae_ne (r : ℝ) : ∀ᵐ t : ℝ, 1 - t * r ≠ 0 := by
  have : {t : ℝ | ¬ (1 - t * r ≠ 0)} ⊆ {r⁻¹} := by
    intro t ht
    simp only [ne_eq, not_not, Set.mem_ofPred_eq] at ht
    have hr : r ≠ 0 := by rintro rfl; simp at ht
    simp only [Set.mem_singleton_iff]
    field_simp; linarith
  rw [ae_iff]
  exact measure_mono_null this (by simp)

open MeasureTheory in
lemma logF_meas (z : ℂ) : Measurable (fun t : ℝ => Complex.log (1 - t * z) / t) := by
  refine Measurable.div ?_ (by fun_prop)
  exact Complex.measurable_log.comp (by fun_prop)

open MeasureTheory in
lemma logF_int (z : ℂ) : IntervalIntegrable (fun t : ℝ => Complex.log (1 - t * z) / t)
    volume 0 1 := by
  refine (bound_int ‖z‖).mono_fun' (logF_meas z).aestronglyMeasurable ?_
  rw [Set.uIoc_of_le zero_le_one]
  refine (ae_restrict_iff' measurableSet_Ioc).2 ?_
  filter_upwards [ae_ne ‖z‖] with t ht htm
  exact logF_bound z t htm ht

lemma slit_seg {z : ℂ} (h : 1 - z ∈ Complex.slitPlane) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) :
    1 - t * z ∈ Complex.slitPlane := by
  have := Complex.starConvex_one_slitPlane h (a := 1 - t) (b := t) (by linarith [ht.2]) ht.1 (by ring)
  convert this using 1
  simp only [Complex.real_smul]; push_cast; ring

open MeasureTheory Filter Topology in
lemma hasDerivAt_Li2 {z : ℂ} (hz : z ≠ 0) (h : 1 - z ∈ Complex.slitPlane) :
    HasDerivAt Li2 (-(Complex.log (1 - z)) / z) z := by
  -- uniform neighbourhood
  have hopen : IsOpen {p : ℝ × ℂ | 1 - (p.1 : ℂ) * p.2 ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage (by fun_prop)
  obtain ⟨U, V, hU, hV, hUI, hzV, hUV⟩ := generalized_tube_lemma (isCompact_Icc (a := (0:ℝ)) (b := 1))
    (isCompact_singleton (x := z)) hopen (by
      rintro ⟨t, w⟩ ⟨ht, hw⟩
      simp only [Set.mem_singleton_iff] at hw
      subst hw
      exact slit_seg h ht)
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 hV z (hzV rfl)
  have hball : ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ w ∈ Metric.closedBall z (ε / 2), 1 - (t:ℂ) * w ∈ Complex.slitPlane := by
    intro t ht w hw
    refine hUV (Set.mk_mem_prod (hUI ht) (hεV ?_))
    exact Metric.closedBall_subset_ball (by linarith) hw
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0:ℝ)) (b := 1)).prod
      (isCompact_closedBall z (ε / 2))).exists_bound_of_continuousOn
      (f := fun p : ℝ × ℂ => -1 / (1 - (p.1 : ℂ) * p.2)) (by
        refine ContinuousOn.div continuousOn_const (by fun_prop) ?_
        rintro ⟨t, w⟩ ⟨ht, hw⟩
        exact Complex.slitPlane_ne_zero (hball t ht w hw))
  have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun (w : ℂ) (t : ℝ) => Complex.log (1 - t * w) / t)
    (F' := fun (w : ℂ) (t : ℝ) => -1 / (1 - (t : ℂ) * w)) (x₀ := z) (a := 0) (b := 1) (μ := volume)
    (s := Metric.ball z (ε / 2)) (bound := fun _ => C)
    (Metric.ball_mem_nhds z (by linarith))
    (Eventually.of_forall fun w => (logF_meas w).aestronglyMeasurable)
    (logF_int z)
    (by
      refine Measurable.aestronglyMeasurable ?_
      fun_prop)
    (by
      refine Eventually.of_forall fun t ht w hw => ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      exact hC (t, w) ⟨⟨ht.1.le, ht.2⟩, Metric.ball_subset_closedBall hw⟩)
    intervalIntegrable_const
    (by
      refine Eventually.of_forall fun t ht w hw => ?_
      rw [Set.uIoc_of_le zero_le_one] at ht
      have hs := hball t ⟨ht.1.le, ht.2⟩ w (Metric.ball_subset_closedBall hw)
      have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.1.ne'
      have h1 : HasDerivAt (fun w : ℂ => 1 - (t : ℂ) * w) (-(t:ℂ)) w := by
        simpa using ((hasDerivAt_id w).const_mul (t : ℂ)).const_sub 1
      have h2 := (h1.clog hs).div_const (t : ℂ)
      have := Complex.slitPlane_ne_zero hs
      exact h2.congr_deriv (by field_simp))
  have h3 := hmain.2.neg
  have h4 : ∫ t in (0:ℝ)..1, -1 / (1 - (t : ℂ) * z) = Complex.log (1 - z) / z := by
    have h5 : ∀ t ∈ Set.uIcc (0:ℝ) 1, HasDerivAt (fun t : ℝ => Complex.log (1 - (t:ℂ) * z) / z)
        (-1 / (1 - (t : ℂ) * z)) t := by
      intro t ht
      rw [Set.uIcc_of_le zero_le_one] at ht
      have hs := slit_seg h ht
      have h1 : HasDerivAt (fun t : ℝ => 1 - (t : ℂ) * z) (-z) t := by
        simpa using ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const z).const_sub 1
      have h2 := (h1.clog_real hs).div_const z
      have := Complex.slitPlane_ne_zero hs
      exact h2.congr_deriv (by field_simp)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt h5]
    · simp
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le zero_le_one]
      refine ContinuousOn.div continuousOn_const (by fun_prop) ?_
      intro t ht
      exact Complex.slitPlane_ne_zero (slit_seg h ht)
  rw [h4] at h3
  exact h3.congr_deriv (by ring)

open Filter Topology in
/-- left continuity of the logarithm at the cut -/
lemma log_left {a : ℂ} (ha : a ≠ 1) :
    Tendsto (fun δ : ℝ => Complex.log (1 - a * e (-δ))) (𝓝[>] 0) (𝓝 (Complex.log (1 - a))) := by
  have hc : Continuous (fun δ : ℝ => 1 - a * e (-δ)) := by unfold e; fun_prop
  have h0 : (1 - a * e (-((0:ℝ):ℂ))) = 1 - a := by simp [e_zero]
  have hT : Tendsto (fun δ : ℝ => 1 - a * e (-δ)) (𝓝[>] 0) (𝓝 (1 - a)) := by
    have := hc.tendsto 0
    rw [h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  by_cases hs : 1 - a ∈ Complex.slitPlane
  · exact ((continuousAt_clog hs).tendsto).comp hT
  · rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hs
    obtain ⟨h1, h2⟩ := hs
    have h3 : 1 - a ≠ 0 := sub_ne_zero.2 ha.symm
    have h4 : (1 - a).re < 0 := by
      refine lt_of_le_of_ne h1 fun h => h3 (Complex.ext (by simpa using h) (by simpa using h2))
    have h5 := Complex.continuousWithinAt_log_of_re_neg_of_im_zero h4 h2
    refine h5.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hT, ?_⟩)
    have h6 : Set.Ioo (0:ℝ) (1/2) ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT (by norm_num)
    filter_upwards [h6] with δ hδ
    have h7 : a.im = 0 := by simpa using h2
    have h8 : 1 < a.re := by simp at h4; linarith
    have h9 : a = (a.re : ℂ) := Complex.ext (by simp) (by simp [h7])
    have h10 : (e (-δ)).im = - Real.sin (2 * Real.pi * δ) := by
      unfold e
      have : 2 * (Real.pi : ℂ) * I * (-δ) = ((-(2 * Real.pi * δ) : ℝ) : ℂ) * I := by push_cast; ring
      rw [this, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    show 0 ≤ (1 - a * e (-δ)).im
    rw [h9, Complex.sub_im, Complex.im_ofReal_mul, h10]
    have h11 : 0 ≤ Real.sin (2 * Real.pi * δ) := by
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · have := Real.pi_pos; have := hδ.1; positivity
      · have := Real.pi_pos; nlinarith [hδ.2]
    simp only [Complex.one_im]
    nlinarith

open Filter Topology MeasureTheory in
lemma Li2_left {z : ℂ} (_hz : z ≠ 1) :
    Tendsto (fun δ : ℝ => Li2 (z * e (-δ))) (𝓝[>] 0) (𝓝 (Li2 z)) := by
  unfold Li2
  refine Tendsto.neg ?_
  have hn : ∀ δ : ℝ, ‖z * e (-δ)‖ = ‖z‖ := by
    intro δ
    rw [norm_mul, norm_e]; simp
  refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (fun t : ℝ => 3 / 2 * ‖z‖ + 2 * ‖z‖ * (|Real.log (1 - t * ‖z‖)| + Real.log (1 + ‖z‖) + Real.pi))
    (Eventually.of_forall fun δ => (logF_meas _).aestronglyMeasurable) ?_ (bound_int ‖z‖) ?_
  · refine Eventually.of_forall fun δ => ?_
    filter_upwards [ae_ne ‖z‖] with t ht htm
    rw [Set.uIoc_of_le zero_le_one] at htm
    have := logF_bound (z * e (-δ)) t htm (by rwa [hn])
    rwa [hn] at this
  · filter_upwards [ae_ne ‖z‖] with t ht htm
    rw [Set.uIoc_of_le zero_le_one] at htm
    refine Tendsto.div_const ?_ _
    have h1 : (t : ℂ) * z ≠ 1 := by
      intro h
      apply ht
      have := congrArg norm h
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg htm.1.le, norm_one] at this
      rw [this]; ring
    have := log_left h1
    simpa [mul_assoc] using this

open Filter Topology in
lemma ldil_left {ζ : ℂ} (hζ : e ζ ≠ 1) :
    Tendsto (fun δ : ℝ => ldil (ζ - δ)) (𝓝[>] 0) (𝓝 (ldil ζ)) := by
  have h : ∀ δ : ℝ, e (ζ - δ) = e ζ * e (-δ) := fun δ => by rw [sub_eq_add_neg, e_add]
  unfold ldil
  simp_rw [h]
  refine ((Li2_left hζ).div_const _).add (Tendsto.mul ?_ (log_left hζ))
  have : Tendsto (fun δ : ℝ => ζ - δ) (𝓝 0) (𝓝 (ζ - (0:ℝ))) :=
    (by fun_prop : Continuous fun δ : ℝ => ζ - (δ:ℂ)).tendsto 0
  simp only [Complex.ofReal_zero, sub_zero] at this
  exact this.mono_left nhdsWithin_le_nhds

open Filter Topology in
lemma logom_left {N : ℕ} (hN : N ≠ 0) {ζ : ℂ} (hζ : e ζ ≠ 1) :
    Tendsto (fun δ : ℝ => Complex.log (1 - om N (ζ - δ))) (𝓝[>] 0) (𝓝 (Complex.log (1 - om N ζ))) := by
  have h1 := log_left (om_ne_one hN hζ)
  have h2 : Tendsto (fun δ : ℝ => δ / N) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Tendsto (fun δ : ℝ => δ / N) (𝓝 0) (𝓝 (0 / N)) :=
        (by fun_prop : Continuous fun δ : ℝ => δ / (N:ℝ)).tendsto 0
      rw [zero_div] at this
      exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with δ hδ
      have : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
      exact div_pos hδ this
  refine (h1.comp h2).congr fun δ => ?_
  simp only [Function.comp]
  congr 2
  rw [sub_eq_add_neg, om_add]
  congr 1
  unfold om; congr 1; push_cast; ring

open Filter Topology in
lemma qdil_left {N : ℕ} (hN : N ≠ 0) {ζ : ℂ} (hζ : e ζ ≠ 1) :
    Tendsto (fun δ : ℝ => qdil N (ζ - δ)) (𝓝[>] 0) (𝓝 (qdil N ζ)) := by
  unfold qdil
  refine (Complex.continuous_exp.tendsto _).comp (Tendsto.const_mul _ ((ldil_left hζ).neg.add ?_))
  refine tendsto_finsetSum _ fun k _ => Tendsto.const_mul _ ?_
  have h := logom_left hN (ζ := ζ + k) (by rwa [e_add_nat])
  refine h.congr fun δ => ?_
  congr 3; ring

/-- points where all logarithms are evaluated off the cut -/
def Good (N : ℕ) (ζ : ℂ) : Prop :=
  1 - e ζ ∈ Complex.slitPlane ∧ ∀ k : ℕ, 1 - om N (ζ + k) ∈ Complex.slitPlane

lemma good_im {x : ℂ} (h : 0 < x.im) : 1 - e x ∈ Complex.slitPlane := by
  left
  have h1 : ‖e x‖ < 1 := by
    rw [norm_e, Real.exp_lt_one_iff]
    have := Real.pi_pos
    have : 0 < 2 * Real.pi * x.im := by positivity
    linarith
  have h2 := (Complex.abs_re_le_norm (e x)).trans_lt h1
  rw [Complex.sub_re, Complex.one_re]
  linarith [(abs_lt.1 h2).2]

lemma good_re {x : ℂ} (h : ∀ n : ℤ, x.re ≠ n) : 1 - e x ∈ Complex.slitPlane := by
  by_contra hc
  rw [Complex.mem_slitPlane_iff, not_or, not_lt, not_ne_iff] at hc
  obtain ⟨h1, h2⟩ := hc
  have h3 : (e x).im = 0 := by simpa using h2
  have h4 : 1 ≤ (e x).re := by simpa using h1
  have h5 : e (x.re) = ((e x).re / ‖e x‖ : ℝ) := by
    have h6 : e x = e x.re * ‖e x‖ := by
      have h7 : x = x.re + x.im * I := (Complex.re_add_im x).symm
      have h8 : (‖e x‖ : ℂ) = e (x.im * I) := by
        rw [norm_e]; unfold e; push_cast; congr 1
        linear_combination (-2 * (Real.pi : ℂ) * x.im) * Complex.I_sq
      rw [h8, ← e_add, ← h7]
    have h9 : (‖e x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (e_ne x)
    push_cast
    rw [eq_div_iff h9, ← h6]
    exact Complex.ext (by simp) (by simp [h3])
  have h10 : (e x).re / ‖e x‖ = 1 := by
    have h11 : ‖e x‖ = (e x).re := by
      have : e x = ((e x).re : ℂ) := Complex.ext (by simp) (by simp [h3])
      rw [this, Complex.norm_real, Complex.ofReal_re, Real.norm_of_nonneg (by linarith)]
    rw [h11, div_self (by linarith)]
  rw [h10] at h5
  obtain ⟨n, hn⟩ := (e_eq_one_iff _).1 (by simpa using h5)
  exact h n (by exact_mod_cast hn)

lemma Good.of_im {N : ℕ} (hN : N ≠ 0) {ζ : ℂ} (h : 0 < ζ.im) : Good N ζ := by
  have hN' : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  refine ⟨good_im h, fun k => good_im ?_⟩
  rw [Complex.div_natCast_im]
  simp only [Complex.add_im, Complex.natCast_im, add_zero]
  positivity

lemma Good.of_re {N : ℕ} (hN : N ≠ 0) {ζ : ℂ} (h : ∀ n : ℤ, ζ.re ≠ n) : Good N ζ := by
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN
  refine ⟨good_re h, fun k => good_re fun n hn => ?_⟩
  rw [Complex.div_natCast_re] at hn
  simp only [Complex.add_re, Complex.natCast_re] at hn
  rw [div_eq_iff hN'] at hn
  apply h (n * N - k)
  push_cast; linarith

lemma re_ne_int_of_strip {ζ : ℂ} (h0 : 0 < ζ.re) (h1 : ζ.re < 1) (n : ℤ) : ζ.re ≠ n := by
  intro h
  rw [h] at h0 h1
  have h2 : (0:ℤ) < n := by exact_mod_cast h0
  have h3 : n < (1:ℤ) := by exact_mod_cast h1
  omega

/-- `r x = ω^x / (1 - ω^x)` -/
noncomputable def rr (N : ℕ) (x : ℂ) : ℂ := om N x / (1 - om N x)

lemma hasDerivAt_logom {N : ℕ} {x : ℂ} (h : 1 - om N x ∈ Complex.slitPlane) :
    HasDerivAt (fun x => Complex.log (1 - om N x)) (-(2 * Real.pi * I / N) * rr N x) x := by
  have := ((hasDerivAt_om N x).const_sub 1).clog h
  exact this.congr_deriv (by unfold rr; ring)

lemma hasDerivAt_loge {x : ℂ} (h : 1 - e x ∈ Complex.slitPlane) :
    HasDerivAt (fun x => Complex.log (1 - e x)) (-(2 * Real.pi * I) * (e x / (1 - e x))) x := by
  have := ((hasDerivAt_e x).const_sub 1).clog h
  exact this.congr_deriv (by ring)

lemma hasDerivAt_ldil {x : ℂ} (h : 1 - e x ∈ Complex.slitPlane) :
    HasDerivAt ldil (-(2 * Real.pi * I) * (x * (e x / (1 - e x)))) x := by
  unfold ldil
  have h1 := ((hasDerivAt_Li2 (e_ne x) h).comp x (hasDerivAt_e x)).div_const (2 * (Real.pi:ℂ) * I)
  have h2 := (hasDerivAt_id x).mul (hasDerivAt_loge h)
  refine (h1.add h2).congr_deriv ?_
  have h3 := e_ne x
  have h4 := Complex.two_pi_I_ne_zero
  have h5 := Complex.slitPlane_ne_zero h
  simp only [id]
  field_simp
  ring

lemma hasDerivAt_qdil {N : ℕ} {x : ℂ} (h : Good N x) :
    HasDerivAt (qdil N) (qdil N x * ((2 * Real.pi * I / N) * (x * (e x / (1 - e x)) -
      (1 / N) * ∑ k ∈ Ico 1 N, ((N : ℂ) - k) * rr N (x + k)))) x := by
  unfold qdil
  have h1 : ∀ k ∈ Ico 1 N, HasDerivAt (fun x => ((N : ℂ) - k) * Complex.log (1 - om N (x + k)))
      (((N : ℂ) - k) * (-(2 * Real.pi * I / N) * rr N (x + k))) x := by
    intro k _
    have := (hasDerivAt_logom (h.2 k)).comp_add_const x (k : ℂ)
    exact this.const_mul _
  have h2 := (((hasDerivAt_ldil h.1).neg.add (HasDerivAt.fun_sum h1)).const_mul (1 / (N : ℂ))).cexp
  refine h2.congr_deriv ?_
  congr 1
  have : ∑ k ∈ Ico 1 N, ((N : ℂ) - k) * (-(2 * Real.pi * I / N) * rr N (x + k)) =
      -(2 * Real.pi * I / N) * ∑ k ∈ Ico 1 N, ((N : ℂ) - k) * rr N (x + k) := by
    rw [mul_sum]; exact sum_congr rfl fun k _ => by ring
  rw [this]; ring

lemma rr_sum {N : ℕ} (hN : N ≠ 0) {x : ℂ} (h : e x ≠ 1) :
    ∑ k ∈ range N, rr N (x + k) = N * (e x / (1 - e x)) := by
  have h1 : ∀ k ∈ range N, rr N (x + k) = 1 / (1 - om N (x + k)) - 1 := by
    intro k _
    have : 1 - om N (x + k) ≠ 0 :=
      sub_ne_zero.2 (om_ne_one hN (by rwa [e_add_nat])).symm
    unfold rr; field_simp; ring
  have h2 : 1 - e x ≠ 0 := sub_ne_zero.2 h.symm
  rw [sum_congr rfl h1, sum_sub_distrib, PF hN h]
  simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
  field_simp; ring

lemma rr_neg {N : ℕ} (x : ℂ) (h : om N x ≠ 1) : rr N (-x) = -1 - rr N x := by
  unfold rr
  rw [om_neg]
  have h1 := om_ne N x
  have h2 : 1 - om N x ≠ 0 := sub_ne_zero.2 h.symm
  have h3 : om N x - 1 ≠ 0 := sub_ne_zero.2 h
  have h4 : 1 - (om N x)⁻¹ = (om N x - 1) / om N x := by field_simp
  rw [h4]; field_simp; ring

/-- the strip -/
def strip : Set ℂ := {ζ | 0 < ζ.re ∧ ζ.re < 1}
lemma strip_open : IsOpen strip :=
  (isOpen_lt continuous_const Complex.continuous_re).inter (isOpen_lt Complex.continuous_re continuous_const)
lemma strip_conn : IsPreconnected strip := by
  have : Convex ℝ strip := (convex_halfSpace_re_gt 0).inter (convex_halfSpace_re_lt 1)
  exact this.isPreconnected

/-- difference of the two sides of the logarithmic product formula -/
noncomputable def DD (N : ℕ) (ζ : ℂ) : ℂ :=
  ∑ k ∈ range N, Complex.log (1 - om N (ζ + k)) - Complex.log (1 - e ζ)

lemma e_ne_one_of_strip {ζ : ℂ} (h : ζ ∈ strip) : e ζ ≠ 1 := by
  intro h1
  obtain ⟨n, rfl⟩ := (e_eq_one_iff _).1 h1
  exact re_ne_int_of_strip h.1 h.2 n (by simp)

open Filter Topology in
lemma tendsto_log_zero (N : ℕ) (hN : N ≠ 0) (ζ : ℂ) :
    Tendsto (fun y : ℝ => Complex.log (1 - om N (ζ + y * I))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun y : ℝ => om N (ζ + y * I)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h2 : ∀ y : ℝ, ‖om N (ζ + y * I)‖ = Real.exp (-(2 * Real.pi / N * y + 2 * Real.pi * ζ.im / N)) := by
      intro y
      unfold om
      rw [norm_e, Complex.div_natCast_im]
      congr 1; simp; ring
    simp_rw [h2]
    refine Real.tendsto_exp_neg_atTop_nhds_zero.comp ?_
    refine tendsto_atTop_add_const_right _ _ (tendsto_id.const_mul_atTop ?_)
    have : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
    have := Real.pi_pos
    positivity
  have h3 : Tendsto (fun y : ℝ => 1 - om N (ζ + y * I)) atTop (𝓝 (1 - 0)) := tendsto_const_nhds.sub h1
  rw [sub_zero] at h3
  have := (continuousAt_clog (x := 1) (by simp)).tendsto.comp h3
  simpa [Function.comp_def] using this

open Filter Topology in
lemma DD_strip {N : ℕ} (hN : N ≠ 0) {ζ : ℂ} (hζ : ζ ∈ strip) : DD N ζ = 0 := by
  have hd : ∀ x ∈ strip, HasDerivAt (DD N) 0 x := by
    intro x hx
    have hg : Good N x := Good.of_re hN (re_ne_int_of_strip hx.1 hx.2)
    have h1 : ∀ k ∈ range N, HasDerivAt (fun x => Complex.log (1 - om N (x + k)))
        (-(2 * Real.pi * I / N) * rr N (x + k)) x := fun k _ =>
      (hasDerivAt_logom (hg.2 k)).comp_add_const x (k : ℂ)
    refine ((HasDerivAt.fun_sum h1).sub (hasDerivAt_loge hg.1)).congr_deriv ?_
    rw [← mul_sum, rr_sum hN (e_ne_one_of_strip hx)]
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN
    field_simp; ring
  have hmem : ∀ y : ℝ, ζ + y * I ∈ strip := by
    intro y; simpa [strip] using hζ
  have hconst : ∀ y : ℝ, DD N (ζ + y * I) = DD N ζ := fun y =>
    strip_open.is_const_of_deriv_eq_zero strip_conn
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv) (hmem y) hζ
  have hlim : Tendsto (fun y : ℝ => DD N (ζ + y * I)) atTop (𝓝 (∑ k ∈ range N, 0 - 0)) := by
    unfold DD
    refine Tendsto.sub (tendsto_finsetSum _ fun k _ => ?_) ?_
    · refine (tendsto_log_zero N hN (ζ + k)).congr fun y => ?_
      congr 3; ring
    · have := tendsto_log_zero 1 one_ne_zero ζ
      simpa [om] using this
  simp_rw [hconst] at hlim
  simpa using tendsto_nhds_unique tendsto_const_nhds hlim

lemma DD_add_one {N : ℕ} (hN : N ≠ 0) (ζ : ℂ) : DD N (ζ + 1) = DD N ζ := by
  unfold DD
  rw [e_add_one]
  congr 1
  have h1 : ∀ k : ℕ, Complex.log (1 - om N (ζ + 1 + k)) = Complex.log (1 - om N (ζ + (k + 1 : ℕ))) := by
    intro k; congr 3; push_cast; ring
  simp_rw [h1]
  have h2 := sum_range_succ (fun k : ℕ => Complex.log (1 - om N (ζ + k))) N
  have h3 := sum_range_succ' (fun k : ℕ => Complex.log (1 - om N (ζ + k))) N
  have h4 : om N (ζ + N) = om N (ζ + (0:ℕ)) := by
    have := om_add_N_int hN ζ 1
    simpa using this
  rw [h2, h4] at h3
  exact (add_right_cancel h3).symm

/-- every non-integral point is an integral translate of a point with `0 < re ≤ 1` -/
lemma reduce (ζ : ℂ) : ∃ (x : ℂ) (n : ℤ), ζ = x + n ∧ 0 < x.re ∧ x.re ≤ 1 := by
  refine ⟨ζ - ((⌈ζ.re⌉ - 1 : ℤ) : ℂ), ⌈ζ.re⌉ - 1, by ring, ?_, ?_⟩
  · have := Int.ceil_lt_add_one ζ.re
    simp; linarith
  · have := Int.le_ceil ζ.re
    simp; linarith

open Filter Topology in
lemma strip_left {ζ : ℂ} (h : ζ.re = 1) : ∀ᶠ δ : ℝ in 𝓝[>] 0, ζ - δ ∈ strip := by
  have h6 : Set.Ioo (0:ℝ) 1 ∈ 𝓝[>] (0:ℝ) := Ioo_mem_nhdsGT (by norm_num)
  filter_upwards [h6] with δ hδ
  constructor
  · simp [h]; exact hδ.2
  · simp [h]; exact hδ.1

open Filter Topology in
lemma DD_zero {N : ℕ} (hN : N ≠ 0) {ζ : ℂ} (hζ : e ζ ≠ 1) : DD N ζ = 0 := by
  obtain ⟨x, n, rfl, h0, h1⟩ := reduce ζ
  have hp : Function.Periodic (DD N) 1 := DD_add_one hN
  have : DD N (x + n) = DD N x := by simpa using (hp.int_mul n) x
  rw [this]
  rw [e_add_int] at hζ
  rcases h1.lt_or_eq with h1 | h1
  · exact DD_strip hN ⟨h0, h1⟩
  · have hl : Tendsto (fun δ : ℝ => DD N (x - δ)) (𝓝[>] 0) (𝓝 (DD N x)) := by
      unfold DD
      refine Tendsto.sub (tendsto_finsetSum _ fun k _ => ?_) ?_
      · refine (logom_left hN (ζ := x + k) (by rwa [e_add_nat])).congr fun δ => ?_
        congr 3; ring
      · have := logom_left one_ne_zero hζ
        simpa [om] using this
    have hl2 : Tendsto (fun δ : ℝ => DD N (x - δ)) (𝓝[>] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [strip_left h1] with δ hδ
      exact (DD_strip hN hδ).symm
    exact tendsto_nhds_unique hl hl2

lemma abel_aux (M : ℂ) (a : ℕ → ℂ) (n : ℕ) :
    ∑ k ∈ range n, (M - k) * (a (k + 1) - a k) =
      ∑ k ∈ range n, a (k + 1) + (M - n) * a n - M * a 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih, sum_range_succ]; push_cast; ring

lemma abel_sum {N : ℕ} (hN : N ≠ 0) (a : ℕ → ℂ) :
    ∑ k ∈ Ico 1 N, ((N : ℂ) - k) * a (k + 1) =
      ∑ k ∈ Ico 1 N, ((N : ℂ) - k) * a k + ∑ k ∈ range N, a (k + 1) - N * a 1 := by
  have h := abel_aux N a N
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (Nat.pos_of_ne_zero hN)] at h
  simp only [Nat.cast_zero, sub_zero, zero_add, sub_self, zero_mul, add_zero] at h
  have h2 : ∑ k ∈ Ico 1 N, ((N : ℂ) - k) * (a (k + 1) - a k) =
      ∑ k ∈ Ico 1 N, ((N : ℂ) - k) * a (k + 1) - ∑ k ∈ Ico 1 N, ((N : ℂ) - k) * a k := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun k _ => by ring
  rw [h2] at h
  rw [range_eq_Ico]
  linear_combination h

lemma ldil_add_one (ζ : ℂ) : ldil (ζ + 1) = ldil ζ + Complex.log (1 - e ζ) := by
  unfold ldil; rw [e_add_one]; ring

lemma om_ne_one' {N : ℕ} (hN : N ≠ 0) {x : ℂ} (h : e x ≠ 1) : 1 - om N x ≠ 0 :=
  sub_ne_zero.2 (om_ne_one hN h).symm

lemma qdil_succ {N : ℕ} (hN : N ≠ 0) {ζ : ℂ} (h : e ζ ≠ 1) :
    qdil N (ζ + 1) * (1 - om N (ζ + 1)) = qdil N ζ := by
  have h1 : e (ζ + 1) ≠ 1 := by rwa [e_add_one]
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  conv_lhs => rw [← Complex.exp_log (om_ne_one' hN h1)]
  unfold qdil
  rw [← Complex.exp_add]
  congr 1
  have h2 := abel_sum hN (fun k => Complex.log (1 - om N (ζ + k)))
  have h3 := DD_zero hN h1
  unfold DD at h3
  rw [e_add_one] at h3
  have h4 : ∀ k : ℕ, Complex.log (1 - om N (ζ + 1 + k)) = Complex.log (1 - om N (ζ + (k + 1 : ℕ))) := by
    intro k; congr 3; push_cast; ring
  simp_rw [h4] at h3 ⊢
  rw [h2, ldil_add_one]
  have h5 : ((1 : ℕ) : ℂ) = 1 := by simp
  simp only [h5] at h2 ⊢
  rw [sub_eq_zero] at h3
  rw [h3]
  field_simp; ring

lemma qdil_ne (N : ℕ) (ζ : ℂ) : qdil N ζ ≠ 0 := Complex.exp_ne_zero _

lemma qdil_add_nat {N : ℕ} (hN : N ≠ 0) {ζ : ℂ} (h : e ζ ≠ 1) (m : ℕ) :
    qdil N (ζ + m) * ∏ k ∈ range m, (1 - om N (ζ + 1 + k)) = qdil N ζ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ← ih, ← qdil_succ hN (ζ := ζ + m) (by rwa [e_add_nat])]
    have h1 : ζ + m + 1 = ζ + (m + 1 : ℕ) := by push_cast; ring
    have h2 : ζ + 1 + m = ζ + (m + 1 : ℕ) := by push_cast; ring
    rw [h1, h2]; ring

lemma prod_om {N : ℕ} (hN : N ≠ 0) {ζ : ℂ} (h : e ζ ≠ 1) :
    ∏ k ∈ range N, (1 - om N (ζ + k)) = 1 - e ζ := by
  have h1 := DD_zero hN h
  unfold DD at h1
  rw [sub_eq_zero] at h1
  rw [← Complex.exp_log (sub_ne_zero.2 h.symm), ← h1, Complex.exp_sum]
  refine prod_congr rfl fun k _ => ?_
  rw [Complex.exp_log (om_ne_one' hN (by rwa [e_add_nat]))]

lemma qdil_add_N {N : ℕ} (hN : N ≠ 0) {ζ : ℂ} (h : e ζ ≠ 1) :
    qdil N (ζ + N) * (1 - e ζ) = qdil N ζ := by
  have h1 := qdil_add_nat hN h N
  rwa [prod_om hN (by rwa [e_add_one]), e_add_one] at h1

/-- the inversion product -/
noncomputable def FF (N : ℕ) (ζ : ℂ) : ℂ :=
  qdil N ζ * qdil N (N - 1 - ζ) * om N (ζ * (ζ - (N - 1)) / 2)

lemma e_neg_ne {ζ : ℂ} (h : e ζ ≠ 1) : e (-ζ) ≠ 1 := by
  rw [e_neg]; simpa using h

lemma e_refl (N : ℕ) (ζ : ℂ) : e (N - 1 - ζ) = e (-ζ) := by
  have : (N : ℂ) - 1 - ζ = -ζ + ((N - 1 : ℤ) : ℂ) := by push_cast; ring
  rw [this, e_add_int]

lemma e_neg_half : e (-(1 / 2)) = -1 := by
  unfold e
  rw [show 2 * (Real.pi : ℂ) * I * (-(1 / 2)) = -(Real.pi * I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

lemma FF_succ {N : ℕ} (hN : N ≠ 0) {ζ : ℂ} (h : e ζ ≠ 1) : FF N (ζ + 1) = FF N ζ := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have h1 := qdil_succ hN h
  have h2 : e (N - 1 - (ζ + 1)) ≠ 1 := by
    rw [e_refl]; exact e_neg_ne (by rwa [e_add_one])
  have h3 := qdil_succ hN h2
  rw [show (N : ℂ) - 1 - (ζ + 1) + 1 = N - 1 - ζ by ring] at h3
  have h4 : om N (N - 1 - ζ) = (om N (ζ + 1))⁻¹ := by
    rw [← om_neg]
    have := om_add_N_int hN (-(ζ + 1)) 1
    rw [← this]; congr 1; push_cast; ring
  have h5 : om N ((ζ + 1) * (ζ + 1 - (N - 1)) / 2) =
      om N (ζ * (ζ - (N - 1)) / 2) * om N (ζ + 1) * (-1) := by
    rw [← e_neg_half, ← om_N_mul hN, ← om_add, ← om_add]
    congr 1; ring
  unfold FF
  rw [← h3, ← h1, h4, h5]
  have := om_ne N (ζ + 1)
  field_simp
  ring

lemma sum_id (N : ℕ) : ∑ j ∈ range N, (j : ℂ) = N * (N - 1) / 2 := by
  induction N with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ih]; push_cast; ring

lemma S1 {N : ℕ} (hN : N ≠ 0) (ζ : ℂ) : ∑ k ∈ Ico 1 N, ((N : ℂ) - k) * rr N (ζ + k) =
    ∑ j ∈ range N, ((N : ℂ) - 1 - j) * rr N (ζ + 1 + j) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  rw [sum_range_succ, sum_Ico_eq_sum_range]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
  push_cast
  rw [show ((M : ℂ) + 1 - 1 - M) = 0 by ring, zero_mul, add_zero]
  refine sum_congr rfl fun k _ => ?_
  congr 1
  · ring
  · congr 1; ring

lemma rr_period {N : ℕ} (hN : N ≠ 0) (x : ℂ) (n : ℤ) : rr N (x + N * n) = rr N x := by
  unfold rr; rw [om_add_N_int hN]

lemma S2 {N : ℕ} (hN : N ≠ 0) {ζ : ℂ} (h : e ζ ≠ 1) :
    ∑ k ∈ Ico 1 N, ((N : ℂ) - k) * rr N (N - 1 - ζ + k) =
    ∑ j ∈ range N, (j : ℂ) * (-1 - rr N (ζ + 1 + j)) := by
  have hr : ∀ j : ℕ, -1 - rr N (ζ + 1 + j) = rr N (-(ζ + 1 + j)) := fun j =>
    (rr_neg _ (om_ne_one hN (by rwa [e_add_nat, e_add_one]))).symm
  simp_rw [hr]
  have hp := rr_period hN
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN
  rw [sum_range_succ', sum_Ico_eq_sum_range, ← sum_range_reflect]
  simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel, Nat.cast_zero, zero_mul, add_zero]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.1 hk
  have h1' : ((1 + (M - 1 - k) : ℕ) : ℂ) = M - k := by
    have : 1 + (M - 1 - k) = M - k := by omega
    rw [this, Nat.cast_sub hk'.le]
  have h3 := hp (-(ζ + 1 + (k + 1))) 2
  push_cast at h1' h3 ⊢
  rw [h1', ← h3]
  congr 1
  · ring
  · congr 1; ring

open Filter Topology in
lemma FF_const_strip {N : ℕ} (hN : N ≠ 0) {x y : ℂ} (hx : x ∈ strip) (hy : y ∈ strip) :
    FF N x = FF N y := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  have hd : ∀ x ∈ strip, HasDerivAt (FF N) 0 x := by
    intro x hx
    have hre := re_ne_int_of_strip hx.1 hx.2
    have hg : Good N x := Good.of_re hN hre
    have hg2 : Good N (N - 1 - x) := by
      refine Good.of_re hN fun n hn => hre (N - 1 - n) ?_
      simp at hn; push_cast; linarith
    have he := e_ne_one_of_strip hx
    have h1 := hasDerivAt_qdil hg
    have h2 := (hasDerivAt_qdil hg2).comp_const_sub ((N : ℂ) - 1) x
    have h3 : HasDerivAt (fun x : ℂ => om N (x * (x - (N - 1)) / 2))
        (2 * Real.pi * I / N * om N (x * (x - (N - 1)) / 2) * (x - (N - 1) / 2)) x := by
      have h4 : HasDerivAt (fun x : ℂ => x * (x - (N - 1)) / 2) (x - (N - 1) / 2) x := by
        have := (((hasDerivAt_id x).mul ((hasDerivAt_id x).sub_const ((N:ℂ) - 1))).div_const 2)
        exact this.congr_deriv (by simp; ring)
      exact (hasDerivAt_om N _).comp x h4
    refine ((h1.mul h2).mul h3).congr_deriv ?_
    have hE : e (N - 1 - x) / (1 - e (N - 1 - x)) = -1 - e x / (1 - e x) := by
      rw [e_refl, e_neg]
      have h5 := e_ne x
      have h6 : 1 - e x ≠ 0 := sub_ne_zero.2 he.symm
      have h7 : e x - 1 ≠ 0 := sub_ne_zero.2 he
      have h8 : 1 - (e x)⁻¹ = (e x - 1) / e x := by field_simp
      rw [h8]; field_simp; ring
    have hS : ∑ k ∈ Ico 1 N, ((N : ℂ) - k) * rr N (x + k) -
        ∑ k ∈ Ico 1 N, ((N : ℂ) - k) * rr N (N - 1 - x + k) =
        (N - 1) * (N * (e x / (1 - e x))) + N * (N - 1) / 2 := by
      rw [S1 hN, S2 hN he, ← sum_sub_distrib, ← sum_id, ← e_add_one x,
        ← rr_sum hN (x := x + 1) (by rwa [e_add_one]), mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by ring
    rw [hE]
    generalize e x / (1 - e x) = E at hS ⊢
    generalize ∑ k ∈ Ico 1 N, ((N : ℂ) - k) * rr N (x + k) = A at hS ⊢
    generalize ∑ k ∈ Ico 1 N, ((N : ℂ) - k) * rr N (N - 1 - x + k) = B at hS ⊢
    have hA : A = B + ((N - 1) * (N * E) + N * (N - 1) / 2) := by linear_combination hS
    rw [hA]
    simp only [Pi.mul_apply]
    field_simp
    ring
  exact strip_open.is_const_of_deriv_eq_zero strip_conn
      (fun x hx => (hd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hd x hx).deriv) hx hy

lemma FF_int {N : ℕ} (hN : N ≠ 0) {ζ : ℂ} (h : e ζ ≠ 1) (n : ℤ) : FF N (ζ + n) = FF N ζ := by
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [← ih, ← FF_succ hN (ζ := ζ + ((n:ℤ):ℂ)) (by rwa [e_add_int])]
    congr 1; push_cast; ring
  | pred n ih =>
    rw [← ih, ← FF_succ hN (ζ := ζ + ((-(n:ℤ) - 1 : ℤ):ℂ)) (by rwa [e_add_int])]
    congr 1; push_cast; ring

lemma FF_symm (N : ℕ) (ζ : ℂ) : FF N (N - 1 - ζ) = FF N ζ := by
  unfold FF
  rw [show (N : ℂ) - 1 - (N - 1 - ζ) = ζ by ring]
  rw [show ((N : ℂ) - 1 - ζ) * (N - 1 - ζ - (N - 1)) / 2 = ζ * (ζ - (N - 1)) / 2 by ring]
  ring

open Filter Topology in
lemma FF_line {N : ℕ} (hN : N ≠ 0) {x y : ℂ} (h1 : x.re = 1) (him : x.im < 0) (hy : y ∈ strip) :
    FF N x = FF N y := by
  have hx : e x ≠ 1 := by
    intro h
    obtain ⟨n, rfl⟩ := (e_eq_one_iff _).1 h
    simp at him
  have hg : Good N (N - 1 - x) := Good.of_im hN (by simpa using him)
  have hcont : ContinuousAt (qdil N) (N - 1 - x) := (hasDerivAt_qdil hg).continuousAt
  have hT : ∀ f : ℝ → ℂ, Continuous f → Tendsto f (𝓝[>] 0) (𝓝 (f 0)) := fun f hf =>
    (hf.tendsto 0).mono_left nhdsWithin_le_nhds
  have hl : Tendsto (fun δ : ℝ => FF N (x - δ)) (𝓝[>] 0) (𝓝 (FF N x)) := by
    unfold FF
    refine ((qdil_left hN hx).mul ?_).mul ?_
    · have h2 := hT (fun δ : ℝ => (N : ℂ) - 1 - (x - δ)) (by fun_prop)
      simp only [Complex.ofReal_zero, sub_zero] at h2
      exact hcont.tendsto.comp h2
    · have h2 := hT (fun δ : ℝ => om N ((x - δ) * (x - δ - (N - 1)) / 2)) (by
        unfold om e; fun_prop)
      simpa using h2
  refine tendsto_nhds_unique hl (tendsto_const_nhds.congr' ?_)
  filter_upwards [strip_left h1] with δ hδ
  exact FF_const_strip hN hy hδ

lemma FF_const {N : ℕ} (hN : N ≠ 0) {x y : ℂ} (hx : e x ≠ 1) (hy : y ∈ strip) :
    FF N x = FF N y := by
  have key : ∀ x : ℂ, e x ≠ 1 → x.im ≤ 0 → FF N x = FF N y := by
    intro x hx him
    obtain ⟨z, n, rfl, h0, h1⟩ := reduce x
    rw [e_add_int] at hx
    rw [FF_int hN hx]
    rcases h1.lt_or_eq with h1 | h1
    · exact FF_const_strip hN ⟨h0, h1⟩ hy
    · refine FF_line hN h1 ?_ hy
      have h2 : z.im ≤ 0 := by simpa using him
      refine lt_of_le_of_ne h2 fun h3 => hx ?_
      have : z = 1 := Complex.ext (by simpa using h1) (by simpa using h3)
      rw [this, e_one]
  rcases le_total x.im 0 with h | h
  · exact key x hx h
  · rw [← FF_symm]
    exact key _ (by rw [e_refl]; exact e_neg_ne hx) (by simpa using h)

/-- the inversion relation -/
lemma inversion {N : ℕ} (hN : N ≠ 0) : ∃ C : ℂ, C ≠ 0 ∧ ∀ x : ℂ, e x ≠ 1 →
    qdil N x * qdil N (N - 1 - x) = C * om N (-(x * (x - (N - 1)) / 2)) := by
  have hm : (1 / 2 : ℂ) ∈ strip := by constructor <;> norm_num
  refine ⟨FF N (1 / 2), ?_, fun x hx => ?_⟩
  · unfold FF
    exact mul_ne_zero (mul_ne_zero (qdil_ne _ _) (qdil_ne _ _)) (om_ne _ _)
  · rw [← FF_const hN hx hm, FF, om_neg, mul_assoc, mul_inv_cancel₀ (om_ne _ _), mul_one]

lemma om_congr_int {N : ℕ} (hN : N ≠ 0) {x y : ℂ} (n : ℤ) (h : x = y + N * n) : om N x = om N y := by
  rw [h, om_add_N_int hN]

lemma kernel {N : ℕ} (hN : N ≠ 0) (μ₁ ν β₀ B₂ B₃ B₄ : ℂ) (hx : e (B₄ - β₀) ≠ 1)
    (hy : e (B₂ - β₀ - μ₁) ≠ 1) (hs : e (B₂ - B₃ + ν - μ₁) ≠ 1) (ht : e (B₄ - B₃ + ν) ≠ 1) :
    braid N μ₁ ν β₀ B₂ B₃ B₄ * braid N ν μ₁ B₄ B₃ (B₂ + 1 - N) β₀ =
      (1 / N) ^ 2 * om N (-(B₃ - β₀ - ν) * (B₄ - B₂ + μ₁) + (N - 1) * (B₄ - B₂ + μ₁ - (B₃ - β₀ - ν))
        + 2 * μ₁ * (B₃ - β₀) + 2 * ν * (B₂ - B₄) - 2 * μ₁ * ν - ν * (N - 1)) *
      ((1 - e (-(B₄ - β₀))) / (1 - om N (-(B₄ - β₀)))) *
      ((1 - e (B₂ - β₀ - μ₁)) / (1 - om N (B₂ - β₀ - μ₁))) := by
  obtain ⟨C, hC, hinv⟩ := inversion hN
  have hx' := e_neg_ne hx
  have hxo := om_ne_one' hN hx'
  have hyo := om_ne_one' hN hy
  have hye : 1 - e (B₂ - β₀ - μ₁) ≠ 0 := sub_ne_zero.2 hy.symm
  -- the four products
  have L1 := hinv _ hx
  have L2 := hinv _ hs
  have L3 := hinv _ ht
  have L4 := hinv _ hy
  have a1 := qdil_add_N hN hx'
  have a2 := qdil_succ hN (ζ := N - 1 - (B₄ - β₀)) (by rwa [e_refl])
  have a3 : om N (N - 1 - (B₄ - β₀) + 1) = om N (-(B₄ - β₀)) :=
    om_congr_int hN 1 (by push_cast; ring)
  rw [a3, show (N : ℂ) - 1 - (B₄ - β₀) + 1 = -(B₄ - β₀) + N by ring] at a2
  have a4 := qdil_add_N hN hy
  have hy2 : e (B₂ - β₀ - μ₁ + N - 1) ≠ 1 := by
    rw [show B₂ - β₀ - μ₁ + N - 1 = B₂ - β₀ - μ₁ + ((N - 1 : ℤ) : ℂ) by push_cast; ring, e_add_int]
    exact hy
  have a5 := qdil_succ hN hy2
  have a6 : om N (B₂ - β₀ - μ₁ + N - 1 + 1) = om N (B₂ - β₀ - μ₁) :=
    om_congr_int hN 1 (by push_cast; ring)
  rw [a6, show B₂ - β₀ - μ₁ + N - 1 + 1 = B₂ - β₀ - μ₁ + N by ring] at a5
  unfold braid qdilT
  rw [show β₀ - B₄ = -(B₄ - β₀) by ring,
    show B₃ - (B₂ + 1 - N) + μ₁ - ν = N - 1 - (B₂ - B₃ + ν - μ₁) by ring,
    show β₀ - (B₂ + 1 - N) + μ₁ = N - 1 - (B₂ - β₀ - μ₁) by ring,
    show B₃ - B₄ - ν + N - 1 = N - 1 - (B₄ - B₃ + ν) by ring,
    show B₃ - B₄ - ν = -(B₄ - B₃ + ν) by ring]
  have hG : om N (-((B₄ - β₀) * (B₄ - β₀ - (N - 1)) / 2)) *
      om N (-((B₂ - B₃ + ν - μ₁) * (B₂ - B₃ + ν - μ₁ - (N - 1)) / 2)) *
      (om N (μ₁ * (B₃ - β₀) + ν * (B₂ - B₄) - μ₁ * ν) *
        om N (ν * (B₂ + 1 - N - B₄) + μ₁ * (B₃ - β₀) - ν * μ₁)) =
      om N (-(B₃ - β₀ - ν) * (B₄ - B₂ + μ₁) + (N - 1) * (B₄ - B₂ + μ₁ - (B₃ - β₀ - ν))
        + 2 * μ₁ * (B₃ - β₀) + 2 * ν * (B₂ - B₄) - 2 * μ₁ * ν - ν * (N - 1)) *
      (om N (-((B₄ - B₃ + ν) * (B₄ - B₃ + ν - (N - 1)) / 2)) * om N ((N - 1) * -(B₄ - B₃ + ν))) *
      (om N (-((B₂ - β₀ - μ₁) * (B₂ - β₀ - μ₁ - (N - 1)) / 2)) * om N ((N - 1) * (B₂ - β₀ - μ₁))) := by
    simp only [← om_add]
    congr 1; ring
  have o1 := om_ne N ((N - 1) * -(B₄ - B₃ + ν))
  have o2 := om_ne N ((N - 1) * (B₂ - β₀ - μ₁))
  have o3 := om_ne N (-((B₄ - B₃ + ν) * (B₄ - B₃ + ν - (N - 1)) / 2))
  have o4 := om_ne N (-((B₂ - β₀ - μ₁) * (B₂ - β₀ - μ₁ - (N - 1)) / 2))
  have q1 := qdil_ne N (B₄ - B₃ + ν)
  have q2 := qdil_ne N (N - 1 - (B₄ - B₃ + ν))
  have q3 := qdil_ne N (N - 1 - (B₂ - β₀ - μ₁))
  have q4 := qdil_ne N (B₂ - β₀ - μ₁ + N - 1)
  have q5 := qdil_ne N (B₂ - β₀ - μ₁)
  have q6 := qdil_ne N (-(B₄ - β₀) + N)
  have P1 : qdil N (B₄ - β₀) * qdil N (-(B₄ - β₀)) =
      C * om N (-((B₄ - β₀) * (B₄ - β₀ - (N - 1)) / 2)) *
        ((1 - e (-(B₄ - β₀))) / (1 - om N (-(B₄ - β₀)))) := by
    rw [← L1, ← a1, ← a2]; field_simp
  have P4 : qdil N (N - 1 - (B₂ - β₀ - μ₁)) * qdil N (B₂ - β₀ - μ₁ + N - 1) =
      C * om N (-((B₂ - β₀ - μ₁) * (B₂ - β₀ - μ₁ - (N - 1)) / 2)) *
        ((1 - om N (B₂ - β₀ - μ₁)) / (1 - e (B₂ - β₀ - μ₁))) := by
    rw [← L4, ← a5, ← a4]; field_simp
  generalize qdil N (B₄ - β₀) = X1 at *
  generalize qdil N (-(B₄ - β₀)) = X2 at *
  generalize qdil N (B₂ - B₃ + ν - μ₁) = S1 at *
  generalize qdil N (N - 1 - (B₂ - B₃ + ν - μ₁)) = S2 at *
  generalize qdil N (B₄ - B₃ + ν) = T1 at *
  generalize qdil N (N - 1 - (B₄ - B₃ + ν)) = T2 at *
  generalize qdil N (B₂ - β₀ - μ₁ + N - 1) = Y1 at *
  generalize qdil N (N - 1 - (B₂ - β₀ - μ₁)) = Y2 at *
  generalize (1 - e (-(B₄ - β₀))) / (1 - om N (-(B₄ - β₀))) = R1 at *
  have hR : (1 - om N (B₂ - β₀ - μ₁)) / (1 - e (B₂ - β₀ - μ₁)) =
      ((1 - e (B₂ - β₀ - μ₁)) / (1 - om N (B₂ - β₀ - μ₁)))⁻¹ := by rw [inv_div]
  have hR0 : (1 - e (B₂ - β₀ - μ₁)) / (1 - om N (B₂ - β₀ - μ₁)) ≠ 0 := div_ne_zero hye hyo
  rw [hR] at P4
  generalize (1 - e (B₂ - β₀ - μ₁)) / (1 - om N (B₂ - β₀ - μ₁)) = R2 at *
  generalize om N (-((B₄ - β₀) * (B₄ - β₀ - (N - 1)) / 2)) = g1 at *
  generalize om N (-((B₂ - B₃ + ν - μ₁) * (B₂ - B₃ + ν - μ₁ - (N - 1)) / 2)) = g2 at *
  generalize om N (-((B₄ - B₃ + ν) * (B₄ - B₃ + ν - (N - 1)) / 2)) = g3 at *
  generalize om N (-((B₂ - β₀ - μ₁) * (B₂ - β₀ - μ₁ - (N - 1)) / 2)) = g4 at *
  generalize om N ((N - 1) * -(B₄ - B₃ + ν)) = f1 at *
  generalize om N ((N - 1) * (B₂ - β₀ - μ₁)) = f2 at *
  generalize om N (μ₁ * (B₃ - β₀) + ν * (B₂ - B₄) - μ₁ * ν) = w1 at *
  generalize om N (ν * (B₂ + 1 - N - B₄) + μ₁ * (B₃ - β₀) - ν * μ₁) = w2 at *
  generalize om N (-(B₃ - β₀ - ν) * (B₄ - B₂ + μ₁) + (N - 1) * (B₄ - B₂ + μ₁ - (B₃ - β₀ - ν))
        + 2 * μ₁ * (B₃ - β₀) + 2 * ν * (B₂ - B₄) - 2 * μ₁ * ν - ν * (N - 1)) = W at *
  calc (1 / (N:ℂ)) * ((X1 * S1) / (T1 * (Y1 * f2))) * w1 *
        ((1 / (N:ℂ)) * ((X2 * S2) / (Y2 * (T2 * f1))) * w2)
      = (1 / (N:ℂ)) ^ 2 * ((X1 * X2) * (S1 * S2) * (w1 * w2)) / ((T1 * T2) * (Y2 * Y1) * (f1 * f2)) := by
        ring
    _ = (1 / (N:ℂ)) ^ 2 * W * R1 * R2 := by
        rw [P1, L2, L3, P4]
        have h1 : C * g1 * R1 * (C * g2) * (w1 * w2) = C * C * R1 * (g1 * g2 * (w1 * w2)) := by ring
        rw [h1, hG]
        have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
        field_simp

lemma pick {N : ℕ} (hN : N ≠ 0) (c : ℤ) (f : ℕ → ℂ) (V : ℂ)
    (hf : ∀ n : ℕ, (N : ℤ) ∣ (n + c) → f n = V) :
    ∑ n ∈ range N, (if (N : ℤ) ∣ (n + c) then f n else 0) = V := by
  have hNz : (N : ℤ) ≠ 0 := by exact_mod_cast hN
  have hNp : (0 : ℤ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have h0 := Int.emod_nonneg (-c) hNz
  have h1 := Int.emod_lt_of_pos (-c) hNp
  have h2 : (((-c) % N).toNat : ℤ) = (-c) % N := Int.toNat_of_nonneg h0
  have h3 : (N : ℤ) ∣ ((((-c) % N).toNat : ℤ) + c) := by
    rw [h2]
    have := Int.emod_add_mul_ediv (-c) N
    exact ⟨-((-c) / N), by linarith⟩
  rw [sum_eq_single ((-c) % N).toNat]
  · rw [if_pos h3, hf _ h3]
  · intro n hn hne
    rw [if_neg]
    intro hd
    apply hne
    have h4 := dvd_sub hd h3
    have h5 := mem_range.1 hn
    obtain ⟨k, hk⟩ := h4
    have h6 : (n : ℤ) < N := by exact_mod_cast h5
    have h7 : (0 : ℤ) ≤ n := by positivity
    have h8 : k = 0 := by
      by_contra hk0
      rcases lt_or_gt_of_ne hk0 with h | h
      · nlinarith
      · nlinarith
    rw [h8] at hk
    have : (n : ℤ) = (((-c) % N).toNat : ℤ) := by linarith
    exact_mod_cast this
  · intro h
    exfalso; apply h
    rw [mem_range]
    have : (((-c) % N).toNat : ℤ) < N := by rw [h2]; exact h1
    exact_mod_cast this

lemma stateSum_eq {N : ℕ} (hN : N ≠ 0) (μ₁ ν β₀ β₂ β₃ β₄ : ℂ) (a b : ℤ)
    (h4 : β₄ = β₂ + μ₁ + a) (h3 : β₃ = β₀ - ν + b) (hx : e (β₄ - β₀) ≠ 1)
    (hy : e (β₂ - β₀ - μ₁) ≠ 1) (hs : e (β₂ - β₃ + ν - μ₁) ≠ 1) (ht : e (β₄ - β₃ + ν) ≠ 1) :
    stateSum N μ₁ ν β₀ β₂ β₃ β₄ =
      om N (-2 * μ₁ * ν + (N - 1) * (ν + 2 * μ₁ + 1)) * ∑ s ∈ range N, om N (-(s * (2 * μ₁ + 1))) := by
  have hN' : (N : ℂ) ≠ 0 := by exact_mod_cast hN
  set y := β₂ - β₀ - μ₁ with hydef
  set Q := om N (-2 * μ₁ * ν + (N - 1) * (ν + 2 * μ₁ + 1)) with hQ
  have hz : e (-(y + 2 * μ₁ + 1)) ≠ 1 := by
    apply e_neg_ne
    have : β₄ - β₀ = y + 2 * μ₁ + 1 + ((a - 1 : ℤ) : ℂ) := by rw [h4, hydef]; push_cast; ring
    rwa [this, e_add_int] at hx
  have hterm : ∀ n₂ n₃ n₄ : ℕ,
      braid N μ₁ ν β₀ (β₂ + n₂) (β₃ + n₃) (β₄ + n₄) *
        braid N ν μ₁ (β₄ + n₄) (β₃ + n₃) (β₂ + n₂ + 1 - N) β₀ =
      (1 / N) ^ 2 * Q * om N (-((a + n₄ - n₂ - 1 : ℤ) * (1 + b) : ℂ)) *
        om N ((-(a + n₄ - n₂ - 1) : ℤ) * n₃) *
        ((1 - e (-(y + 2 * μ₁ + 1))) / (1 - om N (-(β₄ - β₀ + n₄)))) *
        ((1 - e y) / (1 - om N (y + n₂))) := by
    intro n₂ n₃ n₄
    rw [kernel hN μ₁ ν β₀ (β₂ + n₂) (β₃ + n₃) (β₄ + n₄)
      (by rw [show β₄ + n₄ - β₀ = β₄ - β₀ + n₄ by ring, e_add_nat]; exact hx)
      (by rw [show β₂ + n₂ - β₀ - μ₁ = y + n₂ by rw [hydef]; ring, e_add_nat]; exact hy)
      (by
        rw [show β₂ + n₂ - (β₃ + n₃) + ν - μ₁ = β₂ - β₃ + ν - μ₁ + ((n₂ - n₃ : ℤ) : ℂ) by push_cast; ring,
          e_add_int]; exact hs)
      (by
        rw [show β₄ + n₄ - (β₃ + n₃) + ν = β₄ - β₃ + ν + ((n₄ - n₃ : ℤ) : ℂ) by push_cast; ring,
          e_add_int]; exact ht)]
    have e1 : e (-(β₄ + n₄ - β₀)) = e (-(y + 2 * μ₁ + 1)) := by
      rw [show -(β₄ + n₄ - β₀) = -(y + 2 * μ₁ + 1) + ((1 - a - n₄ : ℤ) : ℂ) by
        rw [h4, hydef]; push_cast; ring, e_add_int]
    have e2 : β₂ + n₂ - β₀ - μ₁ = y + n₂ := by rw [hydef]; ring
    rw [e1, e2, e_add_nat, show β₄ + n₄ - β₀ = β₄ - β₀ + n₄ by ring]
    congr 2
    rw [mul_assoc ((1 / (N:ℂ)) ^ 2), mul_assoc ((1 / (N:ℂ)) ^ 2), hQ, ← om_add, ← om_add]
    congr 1
    refine om_congr_int hN ((a + n₄ - n₂ - 1) - (b + n₃)) ?_
    rw [h4, h3]; push_cast; ring
  unfold stateSum
  simp_rw [hterm]
  -- sum over n₃
  have h3sum : ∀ n₂ n₄ : ℕ, ∑ n₃ ∈ range N, ((1 / (N:ℂ)) ^ 2 * Q * om N (-((a + n₄ - n₂ - 1 : ℤ) * (1 + b) : ℂ)) *
        om N ((-(a + n₄ - n₂ - 1) : ℤ) * n₃) *
        ((1 - e (-(y + 2 * μ₁ + 1))) / (1 - om N (-(β₄ - β₀ + n₄)))) *
        ((1 - e y) / (1 - om N (y + n₂)))) =
      (1 / N) * Q * ((1 - e y) / (1 - om N (y + n₂))) *
        (if (N : ℤ) ∣ (n₄ + (a - n₂ - 1)) then
          ((1 - e (-(y + 2 * μ₁ + 1))) / (1 - om N (-(β₄ - β₀ + n₄)))) else 0) := by
    intro n₂ n₄
    have hr := root_sum hN (-(a + n₄ - n₂ - 1))
    have hiff : (N : ℤ) ∣ -(a + n₄ - n₂ - 1) ↔ (N : ℤ) ∣ (n₄ + (a - n₂ - 1)) := by
      rw [dvd_neg]; rw [show (a + n₄ - n₂ - 1 : ℤ) = n₄ + (a - n₂ - 1) by ring]
    rw [← sum_mul, ← sum_mul, ← mul_sum, hr]
    by_cases hd : (N : ℤ) ∣ (n₄ + (a - n₂ - 1))
    · rw [if_pos (hiff.2 hd), if_pos hd]
      obtain ⟨k, hk⟩ := hd
      have : om N (-((a + n₄ - n₂ - 1 : ℤ) * (1 + b) : ℂ)) = 1 := by
        refine (om_congr_int hN (y := 0) (-k * (1 + b)) ?_).trans (om_zero N)
        rw [show (a + n₄ - n₂ - 1 : ℤ) = N * k by rw [← hk]; ring]
        push_cast; ring
      rw [this]; field_simp
    · rw [if_neg (fun h => hd (hiff.1 h)), if_neg hd]; ring
  have h34 : ∀ n₂ ∈ range N, ∑ n₃ ∈ range N, ∑ n₄ ∈ range N,
      ((1 / (N:ℂ)) ^ 2 * Q * om N (-((a + n₄ - n₂ - 1 : ℤ) * (1 + b) : ℂ)) *
        om N ((-(a + n₄ - n₂ - 1) : ℤ) * n₃) *
        ((1 - e (-(y + 2 * μ₁ + 1))) / (1 - om N (-(β₄ - β₀ + n₄)))) *
        ((1 - e y) / (1 - om N (y + n₂)))) =
      (1 / N) * Q * ((∑ s ∈ range N, om N (s * (y + n₂))) *
        ∑ t ∈ range N, om N (t * (-(y + 2 * μ₁ + 1) + ((-n₂ : ℤ) : ℂ)))) := by
    intro n₂ _
    rw [sum_comm, sum_congr rfl fun n₄ _ => h3sum n₂ n₄, ← mul_sum,
      pick hN (a - n₂ - 1) _ ((1 - e (-(y + 2 * μ₁ + 1))) / (1 - om N (-(y + 2 * μ₁ + 1) + ((-n₂ : ℤ) : ℂ))))]
    · rw [geom_om hN (by rwa [e_add_nat]), geom_om hN (by rwa [e_add_int]), e_add_nat, e_add_int]
      ring
    · intro n₄ hd
      obtain ⟨k, hk⟩ := hd
      congr 2
      refine om_congr_int hN (-k) ?_
      have hk' : (n₄ : ℂ) + (a - n₂ - 1) = N * k := by exact_mod_cast hk
      rw [h4, hydef]; push_cast
      linear_combination -hk'
  rw [sum_congr rfl h34, ← mul_sum]
  have hfin : ∑ n₂ ∈ range N, ((∑ s ∈ range N, om N (s * (y + n₂))) *
        ∑ t ∈ range N, om N (t * (-(y + 2 * μ₁ + 1) + ((-n₂ : ℤ) : ℂ)))) =
      N * ∑ s ∈ range N, om N (-(s * (2 * μ₁ + 1))) := by
    simp_rw [sum_mul_sum]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun s hs' => ?_
    rw [sum_comm]
    have h5 : ∀ t ∈ range N, ∑ n₂ ∈ range N, om N (s * (y + n₂)) *
        om N (t * (-(y + 2 * μ₁ + 1) + ((-n₂ : ℤ) : ℂ))) =
        if s = t then N * om N (-(s * (2 * μ₁ + 1))) else 0 := by
      intro t ht'
      have h6 : ∀ n₂ ∈ range N, om N (s * (y + n₂)) *
        om N (t * (-(y + 2 * μ₁ + 1) + ((-n₂ : ℤ) : ℂ))) =
          om N ((s - t) * y - t * (2 * μ₁ + 1)) * om N (((s : ℤ) - t : ℤ) * n₂) := by
        intro n₂ _
        rw [← om_add, ← om_add]; congr 1; push_cast; ring
      rw [sum_congr rfl h6, ← mul_sum, root_sum hN]
      by_cases hst : s = t
      · subst hst
        simp only [sub_self, dvd_zero, if_true, zero_mul, zero_sub]
        ring
      · rw [if_neg hst, if_neg, mul_zero]
        rintro ⟨k, hk⟩
        have h7 : (s : ℤ) < N := by exact_mod_cast mem_range.1 hs'
        have h8 : (t : ℤ) < N := by exact_mod_cast mem_range.1 ht'
        have h9 : (0 : ℤ) ≤ s := by positivity
        have h10 : (0 : ℤ) ≤ t := by positivity
        have h11 : k = 0 := by
          by_contra hk0
          rcases lt_or_gt_of_ne hk0 with h | h
          · nlinarith
          · nlinarith
        rw [h11] at hk
        apply hst
        have : (s : ℤ) = t := by linarith
        exact_mod_cast this
    rw [sum_congr rfl h5, sum_ite_eq]
    simp [hs']
  rw [hfin]
  generalize ∑ s ∈ range N, om N (-(s * (2 * μ₁ + 1))) = S
  field_simp

/-- closed form for two different eigenlines -/
noncomputable def QV (N : ℕ) (μ₁ ν : ℂ) : ℂ :=
  om N (-2 * μ₁ * ν + (N - 1) * (μ₁ + ν + 1 / 2)) * bracket N (μ₁ + 1 / 2)
/-- closed form for equal eigenlines -/
noncomputable def PV (N : ℕ) (μ₁ μ₂ : ℂ) : ℂ :=
  om N (2 * μ₁ * μ₂ - (N - 1) * (μ₁ + μ₂ + 1 / 2)) * bracket N (μ₁ + 1 / 2)

lemma QV_sum (N : ℕ) (μ₁ ν : ℂ) :
    om N (-2 * μ₁ * ν + (N - 1) * (ν + 2 * μ₁ + 1)) * ∑ s ∈ range N, om N (-(s * (2 * μ₁ + 1))) =
      QV N μ₁ ν := by
  unfold QV bracket
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [← om_add, ← om_add]; congr 1; ring

lemma bracket_refl {N : ℕ} (hN : N ≠ 0) (x : ℂ) : bracket N (N - x) = bracket N x := by
  unfold bracket
  rw [← sum_range_reflect]
  refine sum_congr rfl fun k hk => ?_
  have hk' := mem_range.1 hk
  have h1 : ((N - 1 - k : ℕ) : ℂ) = N - 1 - k := by
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
  rw [h1]
  refine om_congr_int hN (2 * k - N + 1) ?_
  push_cast; ring

lemma QV_flip2 {N : ℕ} (hN : N ≠ 0) (μ₁ μ₂ : ℂ) : QV N μ₁ (N - 1 - μ₂) = PV N μ₁ μ₂ := by
  unfold QV PV
  congr 1
  refine om_congr_int hN (N - 1) ?_
  push_cast; ring

lemma QV_flip1 {N : ℕ} (hN : N ≠ 0) (μ₁ μ₂ : ℂ) : QV N (N - 1 - μ₁) μ₂ = PV N μ₁ μ₂ := by
  unfold QV PV
  rw [show (N : ℂ) - 1 - μ₁ + 1 / 2 = N - (μ₁ + 1 / 2) by ring, bracket_refl hN]
  congr 1
  refine om_congr_int hN (N - 1) ?_
  push_cast; ring

lemma PV_flip {N : ℕ} (hN : N ≠ 0) (μ₁ μ₂ : ℂ) : PV N (N - 1 - μ₁) (N - 1 - μ₂) = PV N μ₁ μ₂ := by
  unfold PV
  rw [show (N : ℂ) - 1 - μ₁ + 1 / 2 = N - (μ₁ + 1 / 2) by ring, bracket_refl hN]
  congr 2
  ring

lemma qp_ne {N : ℕ} (hN : N ≠ 0) {n : ℕ} (hn : n < N) : qp N (om N 1) n ≠ 0 := by
  unfold qp
  rw [prod_ne_zero_iff]
  intro j hj
  have hj' := mem_range.1 hj
  rw [← om_add, sub_ne_zero]
  intro h
  have h1 : om N ((j + 1 : ℤ) : ℂ) = 1 := by rw [h]; congr 1; push_cast; ring
  rw [om_int_eq_one_iff hN] at h1
  have := Int.le_of_dvd (by positivity) h1
  omega

lemma pinched_eq {N : ℕ} (hN : N ≠ 0) (μ₁ μ₂ : ℂ) : pinchedValue N μ₁ μ₂ = PV N μ₁ μ₂ := by
  unfold pinchedValue PV bracket
  rw [mul_sum]
  refine sum_congr rfl fun n₂ hn₂ => ?_
  have h2 := mem_range.1 hn₂
  rw [sum_eq_single 0]
  · rw [sum_eq_single n₂]
    · have hq := qp_ne hN h2
      have h1 : pinchedBraid N μ₁ μ₂ 0 n₂ 0 n₂ = om N (μ₁ * μ₂) := by
        simp [pinchedBraid, qp]
      have h3 : pinchedBraid N μ₂ μ₁ n₂ 0 n₂ 0 = om N (n₂ * (0 - 2 * μ₁) + μ₂ * μ₁) := by
        unfold pinchedBraid
        rw [if_pos ⟨rfl, le_rfl⟩]
        simp only [Nat.sub_self, Nat.cast_zero]
        have : ∀ a, qp N a 0 = 1 := fun a => by simp [qp]
        rw [this, this, one_mul, mul_div_cancel_right₀ _ hq]
      rw [h1, h3, ← om_add, ← om_add, ← om_add]
      refine om_congr_int hN n₂ ?_
      push_cast; ring
    · intro n₄ _ hne
      have : pinchedBraid N μ₂ μ₁ n₄ 0 n₂ 0 = 0 := by
        unfold pinchedBraid
        rw [if_neg]; rintro ⟨h, _⟩; omega
      rw [this]; ring
    · intro h; exact absurd hn₂ h
  · intro n₃ _ hne
    refine sum_eq_zero fun n₄ _ => ?_
    have : pinchedBraid N μ₂ μ₁ n₄ n₃ n₂ 0 = 0 := by
      unfold pinchedBraid
      rw [if_neg]; rintro ⟨_, h⟩; omega
    rw [this]; ring
  · intro h; exact absurd (mem_range.2 (Nat.pos_of_ne_zero hN)) h

/-- the 2x2 determinant of two rows -/
def dd (v w : Fin 2 → ℂ) : ℂ := v 0 * w 1 - v 1 * w 0

lemma dd_ne {v w : Fin 2 → ℂ} (h : LinearIndependent ℂ ![v, w]) : dd v w ≠ 0 := by
  rw [LinearIndependent.pair_iff] at h
  intro hd
  unfold dd at hd
  have h1 := h (w 1) (-(v 1)) (by
    funext i; fin_cases i
    · simp; linear_combination hd
    · simp; ring)
  have h2 := h (w 0) (-(v 0)) (by
    funext i; fin_cases i
    · simp; ring
    · simp; linear_combination -hd)
  have h3 := h 1 0 (by
    funext i; fin_cases i
    · simpa using h2.2
    · simpa using h1.2)
  exact one_ne_zero h3.1

lemma seg_mul {v u : Fin 2 → ℂ} {G : Matrix (Fin 2) (Fin 2) ℂ} {c : ℂ} (hc : c ≠ 0)
    (h : Matrix.vecMul v G = c • v) : segParam v (G.mulVec u) = c⁻¹ * segParam v u := by
  unfold segParam
  rw [Matrix.dotProduct_mulVec, h, smul_dotProduct, smul_eq_mul]
  by_cases h0 : v ⬝ᵥ u = 0
  · simp [h0]
  · field_simp

lemma seg_ne {v w u : Fin 2 → ℂ} (hd : dd v w ≠ 0) (hu : u 0 ≠ 0) (hv : segParam v u ≠ 0)
    (hw : segParam w u ≠ 0) : segParam w u ≠ segParam v u := by
  intro h
  unfold segParam at *
  have hv0 : v ⬝ᵥ u ≠ 0 := fun h' => hv (by rw [h', div_zero])
  have hw0 : w ⬝ᵥ u ≠ 0 := fun h' => hw (by rw [h', div_zero])
  rw [div_eq_div_iff hw0 hv0] at h
  simp only [dotProduct, Fin.sum_univ_two] at h
  apply mul_ne_zero hd hu
  unfold dd
  linear_combination -h

lemma value_of_coloring {N : ℕ} (hN : N ≠ 0) (G₁ G₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (v w : Fin 2 → ℂ) (hd : dd v w ≠ 0) (κ ν : ℂ)
    (h1v : Matrix.vecMul v G₁.1 = e (-κ) • v) (h2v : Matrix.vecMul v G₂.1 = e ν • v)
    (h1w : Matrix.vecMul w G₁.1 = e κ • w) (h2w : Matrix.vecMul w G₂.1 = e (-ν) • w)
    (c : Coloring G₁ G₂ v w) :
    stateSum N κ ν c.β₀ c.β₂ c.β₃ c.β₄ = QV N κ ν := by
  have s1 : ∀ u, segParam v (G₁.1.mulVec u) = e κ * segParam v u := fun u => by
    rw [seg_mul (e_ne _) h1v, e_neg, inv_inv]
  have s2 : ∀ u, segParam v (G₂.1.mulVec u) = e (-ν) * segParam v u := fun u => by
    rw [seg_mul (e_ne _) h2v, e_neg]
  have s3 : ∀ u, segParam w (G₁.1.mulVec u) = e (-κ) * segParam w u := fun u => by
    rw [seg_mul (e_ne _) h1w, e_neg]
  have s4 : ∀ u, segParam w (G₂.1.mulVec u) = e ν * segParam w u := fun u => by
    rw [seg_mul (e_ne _) h2w, e_neg, inv_inv]
  have b0 := c.seg₀
  have b2 := c.seg₂
  have b3 := c.seg₃
  have b4 := c.seg₄
  have nv : segParam v c.u ≠ 0 := b0 ▸ e_ne _
  have nw : segParam w c.u ≠ 0 := b4 ▸ e_ne _
  have ek := e_ne κ
  have en := e_ne ν
  have h4 : ∃ a : ℤ, c.β₄ - c.β₂ - κ = a := by
    rw [← e_eq_one_iff, e_sub, e_sub, b4, b2, s3, e_neg]
    field_simp
  have h3 : ∃ b : ℤ, c.β₃ - c.β₀ + ν = b := by
    rw [← e_eq_one_iff, e_add, e_sub, b3, b0, s2, e_neg]
    field_simp
  obtain ⟨a, ha⟩ := h4
  obtain ⟨b, hb⟩ := h3
  rw [stateSum_eq hN κ ν _ _ _ _ a b (by linear_combination ha) (by linear_combination hb), QV_sum]
  · rw [e_sub, b4, b0]
    intro h
    exact seg_ne hd c.north nv nw ((div_eq_one_iff_eq nv).1 h)
  · rw [e_sub, e_sub, b2, b0, div_div, mul_comm (segParam v c.u), ← s1]
    have n1 : segParam v (G₁.1.mulVec c.u) ≠ 0 := by rw [s1]; exact mul_ne_zero ek nv
    intro h
    exact seg_ne hd c.west n1 (b2 ▸ e_ne _) ((div_eq_one_iff_eq n1).1 h)
  · have n1 : segParam v (G₁.1.mulVec (G₂.1.mulVec c.u)) ≠ 0 := by
      rw [s1, s2]; exact mul_ne_zero ek (mul_ne_zero (e_ne _) nv)
    have n2 : segParam w (G₁.1.mulVec (G₂.1.mulVec c.u)) ≠ 0 := by
      rw [s3, s4]; exact mul_ne_zero (e_ne _) (mul_ne_zero en nw)
    have hS : (G₁.1.mulVec (G₂.1.mulVec c.u)) 0 ≠ 0 := by
      have := c.south
      rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.mulVec_mulVec] at this
      exact this
    have : e (c.β₂ - c.β₃ + ν - κ) =
        segParam w (G₁.1.mulVec (G₂.1.mulVec c.u)) / segParam v (G₁.1.mulVec (G₂.1.mulVec c.u)) := by
      rw [e_sub, e_add, e_sub, b2, b3, s3, s1, s3, s4, s2, e_neg κ]
      have := e_ne (-ν)
      field_simp
    rw [this]
    intro h
    exact seg_ne hd hS n1 n2 ((div_eq_one_iff_eq n1).1 h)
  · have n1 : segParam v (G₂.1.mulVec c.u) ≠ 0 := b3 ▸ e_ne _
    have n2 : segParam w (G₂.1.mulVec c.u) ≠ 0 := by rw [s4]; exact mul_ne_zero en nw
    have : e (c.β₄ - c.β₃ + ν) =
        segParam w (G₂.1.mulVec c.u) / segParam v (G₂.1.mulVec c.u) := by
      rw [e_add, e_sub, b4, b3, s4]; ring
    rw [this]
    intro h
    exact seg_ne hd c.east n1 n2 ((div_eq_one_iff_eq n1).1 h)

lemma first_coord {G : Matrix (Fin 2) (Fin 2) ℂ} {α β δ : ℂ} (hδ : δ ≠ 0) (y : ℂ)
    (h1 : Matrix.vecMul ![1, 1] G = α • ![1, 1]) (h2 : Matrix.vecMul ![-δ, δ] G = β • ![-δ, δ]) :
    2 * (G.mulVec ![1, y]) 0 = (α + β) + y * (α - β) := by
  have a0 := congrFun h1 0
  have a1 := congrFun h1 1
  have c0 := congrFun h2 0
  have c1 := congrFun h2 1
  simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at a0 a1 c0 c1 ⊢
  have c0' : -G 0 0 + G 1 0 = -β := by
    apply mul_left_cancel₀ hδ; linear_combination c0
  have c1' : -G 0 1 + G 1 1 = β := by
    apply mul_left_cancel₀ hδ; linear_combination c1
  linear_combination a0 - c0' + y * (a1 - c1')

lemma bad_finite {α β : ℂ} (hα : α ≠ 0) : {y : ℂ | (α + β) + y * (α - β) = 0}.Finite := by
  by_cases h : α - β = 0
  · have : {y : ℂ | (α + β) + y * (α - β) = 0} = ∅ := by
      ext y
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rw [h, mul_zero, add_zero]
      intro h'
      apply hα
      have h2 : (2 : ℂ) ≠ 0 := two_ne_zero
      apply mul_left_cancel₀ h2
      linear_combination h + h'
    rw [this]; exact Set.finite_empty
  · refine (Set.finite_singleton (-(α + β) / (α - β))).subset fun y hy => ?_
    simp only [Set.mem_ofPred_eq] at hy
    simp only [Set.mem_singleton_iff]
    rw [eq_div_iff h]; linear_combination hy

lemma exists_coloring (G₁ G₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (δ : ℂ) (hδ : δ ≠ 0)
    (α₁ β₁ α₂ β₂ : ℂ) (hα₁ : α₁ ≠ 0) (hα₂ : α₂ ≠ 0) (hβ₁ : β₁ ≠ 0)
    (h1v : Matrix.vecMul ![1, 1] G₁.1 = α₁ • ![1, 1]) (h2v : Matrix.vecMul ![1, 1] G₂.1 = α₂ • ![1, 1])
    (h1w : Matrix.vecMul ![-δ, δ] G₁.1 = β₁ • ![-δ, δ]) (h2w : Matrix.vecMul ![-δ, δ] G₂.1 = β₂ • ![-δ, δ]) :
    Nonempty (Coloring G₁ G₂ ![1, 1] ![-δ, δ]) := by
  have h12v : Matrix.vecMul ![1, 1] (G₁ * G₂).1 = (α₁ * α₂) • ![1, 1] := by
    rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.vecMul_vecMul, h1v, Matrix.smul_vecMul, h2v, smul_smul]
  have h12w : Matrix.vecMul ![-δ, δ] (G₁ * G₂).1 = (β₁ * β₂) • ![-δ, δ] := by
    rw [Matrix.SpecialLinearGroup.coe_mul, ← Matrix.vecMul_vecMul, h1w, Matrix.smul_vecMul, h2w, smul_smul]
  have hfin := ((((bad_finite (β := β₁) hα₁).union (bad_finite (β := β₂) hα₂)).union
    (bad_finite (β := β₁ * β₂) (mul_ne_zero hα₁ hα₂))).union (Set.finite_singleton (1 : ℂ))).union
    (Set.finite_singleton (-1 : ℂ))
  obtain ⟨y, hy⟩ := hfin.exists_notMem
  simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_singleton_iff, not_or] at hy
  obtain ⟨⟨⟨⟨y1, y2⟩, y3⟩, y4⟩, y5⟩ := hy
  have dv : (![1, 1] : Fin 2 → ℂ) ⬝ᵥ ![1, y] ≠ 0 := by
    simp [dotProduct, Fin.sum_univ_two]
    intro h; apply y5; linear_combination h
  have dw : (![-δ, δ] : Fin 2 → ℂ) ⬝ᵥ ![1, y] ≠ 0 := by
    simp [dotProduct, Fin.sum_univ_two]
    intro h; apply y4; apply mul_left_cancel₀ hδ; linear_combination h
  have sv : segParam ![1, 1] ![1, y] ≠ 0 := div_ne_zero (by simp) dv
  have sw : segParam ![-δ, δ] ![1, y] ≠ 0 := div_ne_zero (by simpa using hδ) dw
  have sw1 : segParam ![-δ, δ] (G₁.1.mulVec ![1, y]) ≠ 0 := by
    rw [seg_mul hβ₁ h1w]; exact mul_ne_zero (inv_ne_zero hβ₁) sw
  have sv2 : segParam ![1, 1] (G₂.1.mulVec ![1, y]) ≠ 0 := by
    rw [seg_mul hα₂ h2v]; exact mul_ne_zero (inv_ne_zero hα₂) sv
  obtain ⟨b0, hb0⟩ := e_surj _ sv
  obtain ⟨b2, hb2⟩ := e_surj _ sw1
  obtain ⟨b3, hb3⟩ := e_surj _ sv2
  obtain ⟨b4, hb4⟩ := e_surj _ sw
  refine ⟨⟨![1, y], by simp, ?_, ?_, ?_, b0, b2, b3, b4, hb0, hb2, hb3, hb4⟩⟩
  · intro h; apply y1; rw [← first_coord hδ y h1v h1w, h, mul_zero]
  · intro h; apply y2; rw [← first_coord hδ y h2v h2w, h, mul_zero]
  · intro h; apply y3; rw [← first_coord hδ y h12v h12w, h, mul_zero]

lemma conj_vecMul (g h : Matrix.SpecialLinearGroup (Fin 2) ℂ) (v : Fin 2 → ℂ) (c : ℂ)
    (hv : Matrix.vecMul v g.1 = c • v) :
    Matrix.vecMul (Matrix.vecMul v h.1) (h⁻¹ * g * h).1 = c • Matrix.vecMul v h.1 := by
  rw [Matrix.vecMul_vecMul, ← Matrix.SpecialLinearGroup.coe_mul,
    show h * (h⁻¹ * g * h) = g * h by group, Matrix.SpecialLinearGroup.coe_mul,
    ← Matrix.vecMul_vecMul, hv, Matrix.smul_vecMul]

lemma dd_conj (h : Matrix.SpecialLinearGroup (Fin 2) ℂ) (v w : Fin 2 → ℂ) :
    dd (Matrix.vecMul v h.1) (Matrix.vecMul w h.1) = dd v w := by
  have hdet := h.2
  rw [Matrix.det_fin_two] at hdet
  simp only [dd, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  linear_combination (v 0 * w 1 - v 1 * w 0) * hdet

lemma comb_div (a b p q D : ℂ) : a * (p / D) + (b * (q / D) + 0) = (a * p + b * q) / D := by ring

lemma exists_gauge (v w : Fin 2 → ℂ) (hd : dd v w ≠ 0) :
    ∃ h : Matrix.SpecialLinearGroup (Fin 2) ℂ, ∃ δ : ℂ, δ ≠ 0 ∧
      Matrix.vecMul v h.1 = ![1, 1] ∧ Matrix.vecMul w h.1 = ![-δ, δ] := by
  obtain ⟨D, hD⟩ : ∃ D, D = v 0 * w 1 - v 1 * w 0 := ⟨_, rfl⟩
  have hD0 : D ≠ 0 := by rw [hD]; exact hd
  refine ⟨⟨!![(w 1 + v 1 * (D / 2)) / D, (w 1 - v 1 * (D / 2)) / D;
      (-w 0 - v 0 * (D / 2)) / D, (-w 0 + v 0 * (D / 2)) / D], ?_⟩,
    D / 2, div_ne_zero hD0 two_ne_zero, ?_, ?_⟩
  · rw [Matrix.det_fin_two_of, div_mul_div_comm, div_mul_div_comm, ← sub_div,
      div_eq_one_iff_eq (mul_ne_zero hD0 hD0)]
    linear_combination (-D) * hD
  · funext i; fin_cases i
    · show v 0 * ((w 1 + v 1 * (D / 2)) / D) + (v 1 * ((-w 0 - v 0 * (D / 2)) / D) + 0) = 1
      rw [comb_div, div_eq_one_iff_eq hD0]
      linear_combination -hD
    · show v 0 * ((w 1 - v 1 * (D / 2)) / D) + (v 1 * ((-w 0 + v 0 * (D / 2)) / D) + 0) = 1
      rw [comb_div, div_eq_one_iff_eq hD0]
      linear_combination -hD
  · funext i; fin_cases i
    · show w 0 * ((w 1 + v 1 * (D / 2)) / D) + (w 1 * ((-w 0 - v 0 * (D / 2)) / D) + 0) = -(D / 2)
      rw [comb_div, div_eq_iff hD0]
      linear_combination (D / 2) * hD
    · show w 0 * ((w 1 - v 1 * (D / 2)) / D) + (w 1 * ((-w 0 + v 0 * (D / 2)) / D) + 0) = D / 2
      rw [comb_div, div_eq_iff hD0]
      linear_combination (-(D / 2)) * hD

lemma isHopfValue {N : ℕ} (hN : N ≠ 0) (g₁ g₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (v w : Fin 2 → ℂ) (hd : dd v w ≠ 0) (κ ν : ℂ)
    (h1v : Matrix.vecMul v g₁.1 = e (-κ) • v) (h2v : Matrix.vecMul v g₂.1 = e ν • v)
    (h1w : Matrix.vecMul w g₁.1 = e κ • w) (h2w : Matrix.vecMul w g₂.1 = e (-ν) • w) :
    IsHopfValue N g₁ g₂ v w κ ν (QV N κ ν) := by
  constructor
  · obtain ⟨h, δ, hδ, hv, hw⟩ := exists_gauge v w hd
    refine ⟨h, ?_⟩
    have a1 := conj_vecMul g₁ h v _ h1v
    have a2 := conj_vecMul g₂ h v _ h2v
    have a3 := conj_vecMul g₁ h w _ h1w
    have a4 := conj_vecMul g₂ h w _ h2w
    rw [hv] at a1 a2 ⊢
    rw [hw] at a3 a4 ⊢
    exact exists_coloring _ _ δ hδ _ _ _ _ (e_ne _) (e_ne _) (e_ne _) a1 a2 a3 a4
  · intro h c
    exact value_of_coloring hN _ _ _ _ (by rwa [dd_conj]) κ ν (conj_vecMul g₁ h v _ h1v)
      (conj_vecMul g₂ h v _ h2v) (conj_vecMul g₁ h w _ h1w) (conj_vecMul g₂ h w _ h2w) c

end OMA.S_arxiv_2509_02365_c2

open OMA.S_arxiv_2509_02365_c2 Complex Finset in
theorem OMA.solution : type_of% @OMA.S_arxiv_2509_02365_c2.main := by
  intro N hN2 g₁ g₂ _ v w hli μ₁ μ₂ h1v h2v h1w h2w
  have hN : N ≠ 0 := by omega
  have hd := dd_ne hli
  have hd' : dd w v ≠ 0 := by
    intro h; apply hd; unfold dd at *; linear_combination -h
  have hA : ∀ ν : ℂ, e ν = e (-μ₂) → IsHopfValue N g₁ g₂ v w μ₁ ν (QV N μ₁ ν) := by
    intro ν hν
    have hν' : e (-ν) = e μ₂ := by rw [e_neg, hν, e_neg, inv_inv]
    exact isHopfValue hN g₁ g₂ v w hd μ₁ ν h1v (by rw [hν]; exact h2v) h1w (by rw [hν']; exact h2w)
  refine ⟨pinched_eq hN μ₁ μ₂, hA, ?_, ?_, ?_⟩
  · rw [pinched_eq hN, ← QV_flip2 hN]
    exact hA _ (e_refl N μ₂)
  · rw [pinched_eq hN, ← QV_flip1 hN]
    have hκ : e (-((N : ℂ) - 1 - μ₁)) = e μ₁ := by rw [e_neg, e_refl, e_neg, inv_inv]
    exact isHopfValue hN g₁ g₂ w v hd' _ μ₂ (by rw [hκ]; exact h1w) h2w
      (by rw [e_refl]; exact h1v) h2v
  · rw [pinched_eq hN, pinched_eq hN, PV_flip hN]
