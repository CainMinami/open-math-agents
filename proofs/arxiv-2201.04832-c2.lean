import OMAStatements.S_arxiv_2201_04832_c2
import Mathlib

/-!
Proof of arxiv-2201.04832-c2. Source of the question: M. Mokhtar-Kharroubi and J. Banasiak,
https://arxiv.org/abs/2201.04832 . The argument below is the contribution of this edition.

Idea. Take `r(x) = x`, `a(x) = 1/√x + x`, `b(x,y) = 2/y` for `0 < x < y`. Suppose that `V` is a
positive `C_0`-semigroup on `L¹((1+x)^α dx)` whose generator extends the operator `A` of the
equation on smooth compactly supported functions. By positivity and local boundedness there are
`l ≥ 0` and `C` such that `‖u‖ ≤ C ‖f‖` whenever `u ≥ 0` is such a function and `l u - A u ≤ f`
(lemma `core`). The functions `u_d(x) = (1 - d/x)_+² (1-x)_+² / x` satisfy
`l u_d - A u_d ≤ (13 + 2 l²) x^(-1/2)` on `(0,1]` and `≤ 0` on `(1,∞)`, uniformly in `d`
(lemma `sub_ineq`), while their norms grow like `log (1/d)` (lemma `w_large`): contradiction.
-/

namespace GF
open MeasureTheory Set Filter Topology OMA.S_arxiv_2201_04832_c2

lemma phi_mono {α : ℝ} {f g : X α} (h : f ≤ g) :
    (L1.integralCLM (E := ℝ) (μ := momentMeasure α)) f ≤ (L1.integralCLM (E := ℝ)) g := by
  have e : ∀ f : X α, (L1.integralCLM (E := ℝ) (μ := momentMeasure α)) f
      = ∫ x, f x ∂(momentMeasure α) := by
    intro f
    rw [← L1.integral_eq, L1.integral_eq_integral]
  rw [e, e]
  exact integral_mono_ae (L1.integrable_coeFn f) (L1.integrable_coeFn g) ((Lp.coeFn_le f g).2 h)

lemma phi_le {α : ℝ} (f : X α) :
    (L1.integralCLM (E := ℝ) (μ := momentMeasure α)) f ≤ ‖f‖ := by
  rw [← L1.integral_eq]
  exact (le_abs_self _).trans (L1.norm_integral_le f)

lemma phi_nonneg {α : ℝ} {f : X α} (h : 0 ≤ f) :
    (L1.integralCLM (E := ℝ) (μ := momentMeasure α)) f = ‖f‖ := by
  rw [← L1.integral_eq, L1.integral_eq_integral, L1.norm_eq_integral_norm]
  refine integral_congr_ae ?_
  have h0 := (Lp.coeFn_nonneg f).2 h
  filter_upwards [h0] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg hx]

lemma core {α : ℝ} {r a : ℝ → ℝ} {b : ℝ → ℝ → ℝ} {V : ℝ → X α →L[ℝ] X α}
    (hV : IsGrowthFragSemigroup α r a b V) :
    ∃ l : ℝ, 0 ≤ l ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ U W F : X α, 0 ≤ U →
      Tendsto (fun t : ℝ => t⁻¹ • (V t U - U)) (𝓝[>] 0) (𝓝 W) → l • U - W ≤ F →
        ‖U‖ ≤ C * ‖F‖ := by
  obtain ⟨M, hM⟩ : ∃ M, ∀ t : Icc (0:ℝ) 1, ‖V t‖ ≤ M := by
    refine banach_steinhaus (g := fun t : Icc (0:ℝ) 1 => V t) (fun f => ?_)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      ((hV.cont f).mono (fun x (hx : x ∈ Icc (0:ℝ) 1) => hx.1))
    exact ⟨C, fun t => hC t t.2⟩
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ⟨0, by simp⟩)
  have hMb : ∀ t ∈ Icc (0:ℝ) 1, ∀ f : X α, ‖V t f‖ ≤ M * ‖f‖ := fun t ht f =>
    ((V t).le_opNorm f).trans (mul_le_mul_of_nonneg_right (hM ⟨t, ht⟩) (norm_nonneg _))
  refine ⟨2 * M, by positivity, 2 * M, by positivity, ?_⟩
  intro U W F hU hW hF
  set l : ℝ := 2 * M with hl
  set Φ := (L1.integralCLM (E := ℝ) (μ := momentMeasure α)) with hΦ
  have hder : ∀ t, 0 ≤ t → HasDerivWithinAt (fun t => V t U) (V t W) (Ici t) t := by
    intro t ht
    rw [← hasDerivWithinAt_Ioi_iff_Ici, hasDerivWithinAt_iff_tendsto_slope' (by simp)]
    have h1 : Tendsto (fun s : ℝ => s - t) (𝓝[>] t) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun s : ℝ => s - t) (𝓝 t) (𝓝 (t - t)) :=
          (continuous_id.sub continuous_const).tendsto t
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact sub_pos.2 (show t < s from hs)
    have h2 := ((V t).continuous.tendsto W).comp (hW.comp h1)
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hs' : 0 ≤ s - t := (sub_pos.2 (show t < s from hs)).le
    have h3 := hV.add t (s - t) ht hs'
    have h4 : V s U = V t (V (s - t) U) := by
      have : t + (s - t) = s := by ring
      rw [this] at h3
      rw [h3]; rfl
    simp only [Function.comp, slope_def_module, map_smul, map_sub, h4]
  have hmono := image_le_of_deriv_right_le_deriv_boundary
    (f := fun t => -(Real.exp (-l * t) * Φ (V t U)))
    (f' := fun t => -(Real.exp (-l * t) * (-l) * Φ (V t U) + Real.exp (-l * t) * Φ (V t W)))
    (a := 0) (b := 1) (B := fun t => -‖U‖ + M * ‖F‖ * t) (B' := fun _ => M * ‖F‖) ?_ ?_ ?_ ?_ ?_ ?_
    (right_mem_Icc.2 zero_le_one)
  · have h5 : Φ (V 1 U) ≤ M * ‖U‖ := (phi_le _).trans (hMb 1 (by simp) U)
    have h6 : Real.exp (-l * 1) * M ≤ 1 / 2 := by
      have h7 : 1 + l ≤ Real.exp l := by linarith [Real.add_one_le_exp l]
      rw [mul_one, Real.exp_neg, ← div_eq_inv_mul, div_le_iff₀ (Real.exp_pos _)]
      rw [hl] at h7 ⊢
      linarith
    have h8 : Real.exp (-l * 1) * Φ (V 1 U) ≤ 1 / 2 * ‖U‖ := by
      calc _ ≤ Real.exp (-l * 1) * (M * ‖U‖) :=
            mul_le_mul_of_nonneg_left h5 (Real.exp_pos _).le
        _ = (Real.exp (-l * 1) * M) * ‖U‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h6 (norm_nonneg _)
    beta_reduce at hmono
    rw [hl]
    linarith
  · refine ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (Φ.continuous.comp_continuousOn ((hV.cont U).mono ?_))).neg
    exact fun x hx => hx.1
  · intro t ht
    have h1 : HasDerivWithinAt (fun t => Φ (V t U)) (Φ (V t W)) (Ici t) t :=
      Φ.hasFDerivAt.comp_hasDerivWithinAt t (hder t ht.1)
    have h2 : HasDerivWithinAt (fun t => Real.exp (-l * t)) (Real.exp (-l * t) * (-l)) (Ici t) t := by
      have := ((hasDerivAt_id t).const_mul (-l)).exp.hasDerivWithinAt (s := Ici t)
      simpa using this
    exact (h2.mul h1).neg
  · have : V 0 U = U := by rw [hV.zero]; rfl
    simp [this, phi_nonneg hU, hΦ]
  · fun_prop
  · intro t ht
    have := ((hasDerivAt_id t).const_mul (M * ‖F‖)).const_add (-‖U‖)
    simpa using this.hasDerivWithinAt
  · intro t ht
    have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ht.1, ht.2.le⟩
    have h1 : V t (l • U - W) ≤ V t F := by
      have := hV.pos t ht.1 (F - (l • U - W)) (sub_nonneg.2 hF)
      rw [map_sub] at this
      exact sub_nonneg.1 this
    have h2 : Φ (V t (l • U - W)) ≤ M * ‖F‖ :=
      (phi_mono h1).trans ((phi_le _).trans (hMb t ht' F))
    have h3 : Φ (V t (l • U - W)) = l * Φ (V t U) - Φ (V t W) := by
      simp only [map_sub, map_smul, smul_eq_mul]
    have h4 : Real.exp (-l * t) ≤ 1 := by
      apply Real.exp_le_one_iff.2
      have : 0 ≤ l * t := mul_nonneg (by positivity) ht.1
      linarith
    have h5 : 0 ≤ M * ‖F‖ := by positivity
    calc _ = Real.exp (-l * t) * Φ (V t (l • U - W)) := by rw [h3]; ring
      _ ≤ Real.exp (-l * t) * (M * ‖F‖) := mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
      _ ≤ 1 * (M * ‖F‖) := mul_le_mul_of_nonneg_right h4 h5
      _ = M * ‖F‖ := one_mul _

end GF

namespace GF
open MeasureTheory Set Filter Topology OMA.S_arxiv_2201_04832_c2

/-- The fragmentation rate of the example. -/
noncomputable def ra (x : ℝ) : ℝ := 1 / √x + x

/-- The binary kernel of the example. -/
noncomputable def rb (x y : ℝ) : ℝ := if 0 < x ∧ x < y then 2 / y else 0

lemma ra_cont : ContinuousOn ra (Ioi 0) := by
  unfold ra
  refine ContinuousOn.add (ContinuousOn.div continuousOn_const Real.continuous_sqrt.continuousOn ?_)
    continuousOn_id
  intro x hx
  exact (Real.sqrt_pos.2 hx).ne'

lemma rb_int {y : ℝ} (f : ℝ → ℝ) :
    EqOn (fun x => f x * rb x y) (fun x => 2 / y * f x) (Ioo 0 y) := by
  intro x hx
  have : 0 < x ∧ x < y := hx
  simp only [rb, this, and_self, if_true]
  ring

lemma pow_int {α y : ℝ} (hα : 0 < α) (hy : 0 < y) :
    ∫ x in Ioo 0 y, x ^ α = y ^ (α + 1) / (α + 1) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hy.le,
    integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith), sub_zero]

lemma hyp {α : ℝ} (hα : 1 < α) : Hypotheses α (fun x => x) ra rb where
  r_cont := continuousOn_id
  r_pos := fun x hx => hx
  r_zero := by
    intro h
    have h1 : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      simpa using h
    rw [intervalIntegrable_inv_iff] at h1
    rcases h1 with h1 | h1
    · norm_num at h1
    · exact h1 (by simp)
  r_top := by
    intro h
    exact not_integrableOn_Ioi_inv (a := 1) (by simpa using h)
  r_growth := ⟨1, fun x hx => by rw [div_self hx.ne']⟩
  a_loc := ra_cont.locallyIntegrableOn measurableSet_Ioi
  a_pos := fun x hx => by
    have := Real.sqrt_pos.2 hx
    unfold ra; positivity
  a_zero := by
    have h1 : Tendsto (fun x : ℝ => √x) (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have := Real.continuous_sqrt.tendsto 0
        rw [Real.sqrt_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with s hs
        exact Real.sqrt_pos.2 hs
    have h2 := tendsto_inv_nhdsGT_zero.comp h1
    refine tendsto_atTop_mono' _ ?_ h2
    filter_upwards [self_mem_nhdsWithin] with s hs
    have : (0:ℝ) < s := hs
    simp only [Function.comp, ra, one_div]
    linarith
  a_top := by
    refine tendsto_atTop_mono (fun x => ?_) tendsto_id
    have : 0 ≤ 1 / √x := by positivity
    simp only [ra, id]
    linarith
  b_meas := by
    unfold rb Function.uncurry
    refine Measurable.ite ?_ (by fun_prop) measurable_const
    exact (measurableSet_lt measurable_const measurable_fst).inter
      (measurableSet_lt measurable_fst measurable_snd)
  b_pos := fun x y hx hxy => by
    have : 0 < y := hx.trans hxy
    simp only [rb, hx, hxy, and_self, if_true]
    positivity
  b_zero := fun x y h => by
    simp only [rb, not_lt.2 h, and_false, if_false]
  b_mass := fun y hy => by
    rw [setIntegral_congr_fun measurableSet_Ioo (rb_int (fun x => x)), integral_const_mul]
    have := pow_int (α := 1) one_pos hy
    simp only [Real.rpow_one] at this
    rw [this]
    norm_num
    field_simp
  b_moment := by
    refine ⟨2 / (α + 1), by rw [div_lt_one (by linarith)]; linarith, fun y hy => ⟨?_, ?_⟩⟩
    · rw [integrableOn_congr_fun (rb_int (fun x => x ^ α)) measurableSet_Ioo]
      have : Continuous (fun x : ℝ => 2 / y * x ^ α) :=
        continuous_const.mul (Real.continuous_rpow_const (by linarith))
      exact (this.integrableOn_Icc (a := 0) (b := y)).mono_set Ioo_subset_Icc_self
    · rw [setIntegral_congr_fun measurableSet_Ioo (rb_int (fun x => x ^ α)), integral_const_mul,
        pow_int (by linarith) hy, Real.rpow_add_one hy.ne']
      have : 0 < y ^ α := Real.rpow_pos_of_pos hy _
      have h2 : α + 1 ≠ 0 := by linarith
      apply le_of_eq
      field_simp
  b_weight := by
    refine ⟨2, fun y hy => ?_⟩
    have hc : ContinuousOn (fun x : ℝ => 2 / y * (1 + x) ^ α) (Icc 0 y) := by
      refine continuousOn_const.mul (ContinuousOn.rpow_const (by fun_prop) ?_)
      intro x hx
      right; linarith
    have hi : IntegrableOn (fun x : ℝ => 2 / y * (1 + x) ^ α) (Ioo 0 y) :=
      (hc.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    refine ⟨?_, ?_⟩
    · rw [integrableOn_congr_fun (rb_int (fun x => (1 + x) ^ α)) measurableSet_Ioo]
      exact hi
    · rw [setIntegral_congr_fun measurableSet_Ioo (rb_int (fun x => (1 + x) ^ α)),
        div_le_iff₀ (Real.rpow_pos_of_pos (by linarith) _)]
      calc _ ≤ ∫ x in Ioo 0 y, 2 / y * (1 + y) ^ α := by
            refine setIntegral_mono_on hi
              ((continuousOn_const.integrableOn_Icc).mono_set Ioo_subset_Icc_self)
              measurableSet_Ioo ?_
            intro x hx
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Real.rpow_le_rpow (by linarith [hx.1]) (by linarith [hx.2]) (by linarith)
        _ = 2 * (1 + y) ^ α := by
            simp [hy.le]
            field_simp

end GF

namespace GF
open MeasureTheory Set Filter Topology OMA.S_arxiv_2201_04832_c2

lemma sqpos_hasDeriv (y : ℝ) : HasDerivAt (fun y : ℝ => (max y 0) ^ 2) (2 * max y 0) y := by
  rcases lt_trichotomy y 0 with h | h | h
  · rw [max_eq_right h.le, mul_zero]
    refine (hasDerivAt_const y (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with z hz
    rw [max_eq_right (le_of_lt hz)]; norm_num
  · subst h
    rw [hasDerivAt_iff_tendsto_slope_zero]
    have h1 : Tendsto (fun t : ℝ => max t 0) (𝓝[≠] 0) (𝓝 (2 * max 0 0)) := by
      have : Continuous (fun t : ℝ => max t 0) := by fun_prop
      have h2 := this.tendsto 0
      simp only [max_self, mul_zero] at h2 ⊢
      exact h2.mono_left nhdsWithin_le_nhds
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    rcases le_total t 0 with h | h
    · simp [max_eq_right h]
    · simp only [zero_add, max_eq_left h, max_self, smul_eq_mul]
      field_simp
      ring
  · rw [max_eq_left h.le]
    have h1 : HasDerivAt (fun y : ℝ => y ^ 2) (2 * y) y := by simpa using hasDerivAt_pow 2 y
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with z hz
    rw [max_eq_left (le_of_lt hz)]

/-- `r u` for the test function. -/
noncomputable def g (d x : ℝ) : ℝ := (max (x - d) 0) ^ 2 * (max (1 - x) 0) ^ 2 / x ^ 2

/-- Derivative of `g`. -/
noncomputable def dg (d x : ℝ) : ℝ :=
  (2 * max (x - d) 0 * (max (1 - x) 0) ^ 2 - (max (x - d) 0) ^ 2 * (2 * max (1 - x) 0)) / x ^ 2
    - 2 * ((max (x - d) 0) ^ 2 * (max (1 - x) 0) ^ 2) / x ^ 3

/-- The test function. -/
noncomputable def w (d x : ℝ) : ℝ := g d x / x

/-- The integrand of the gain term. -/
noncomputable def k (d y : ℝ) : ℝ := ra y * (2 / y) * w d y

lemma g_nonneg (d x : ℝ) : 0 ≤ g d x := by unfold g; positivity
lemma g_lt {d x : ℝ} (h : x ≤ d) : g d x = 0 := by
  simp [g, max_eq_right (sub_nonpos.2 h)]
lemma g_gt {d x : ℝ} (h : 1 ≤ x) : g d x = 0 := by
  simp [g, max_eq_right (sub_nonpos.2 h)]
lemma dg_lt {d x : ℝ} (h : x ≤ d) : dg d x = 0 := by
  simp [dg, max_eq_right (sub_nonpos.2 h)]
lemma dg_gt {d x : ℝ} (h : 1 ≤ x) : dg d x = 0 := by
  simp [dg, max_eq_right (sub_nonpos.2 h)]
lemma w_lt {d x : ℝ} (h : x ≤ d) : w d x = 0 := by simp [w, g_lt h]
lemma w_gt {d x : ℝ} (h : 1 ≤ x) : w d x = 0 := by simp [w, g_gt h]
lemma k_lt {d x : ℝ} (h : x ≤ d) : k d x = 0 := by simp [k, w_lt h]
lemma k_gt {d x : ℝ} (h : 1 ≤ x) : k d x = 0 := by simp [k, w_gt h]

lemma w_nonneg {d : ℝ} (hd : 0 < d) (x : ℝ) : 0 ≤ w d x := by
  rcases le_total x d with h | h
  · rw [w_lt h]
  · exact div_nonneg (g_nonneg d x) (hd.le.trans h)

lemma ra_nonneg {x : ℝ} (h : 0 ≤ x) : 0 ≤ ra x := by unfold ra; positivity

lemma k_nonneg {d : ℝ} (hd : 0 < d) (x : ℝ) : 0 ≤ k d x := by
  rcases le_total x d with h | h
  · rw [k_lt h]
  · have h0 : 0 ≤ x := hd.le.trans h
    exact mul_nonneg (mul_nonneg (ra_nonneg h0) (by positivity)) (w_nonneg hd x)

lemma g_hasDeriv {d : ℝ} (hd : 0 < d) (x : ℝ) : HasDerivAt (g d) (dg d x) x := by
  rcases lt_or_ge x d with h | h
  · rw [dg_lt h.le]
    refine (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with z hz
    exact g_lt (le_of_lt hz)
  · have hx : 0 < x := hd.trans_le h
    have h1 : HasDerivAt (fun x : ℝ => (max (x - d) 0) ^ 2) (2 * max (x - d) 0) x := by
      have h := (sqpos_hasDeriv (x - d)).comp x ((hasDerivAt_id x).sub_const d)
      refine h.congr_deriv ?_
      ring
    have h2 : HasDerivAt (fun x : ℝ => (max (1 - x) 0) ^ 2) (-(2 * max (1 - x) 0)) x := by
      have h := (sqpos_hasDeriv (1 - x)).comp x ((hasDerivAt_id x).const_sub 1)
      refine h.congr_deriv ?_
      ring
    have h3 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    have h4 := (h1.mul h2).div h3 (by positivity)
    refine h4.congr_deriv ?_
    simp only [dg, Pi.mul_apply]
    field_simp
    ring

lemma cont_of {d : ℝ} (hd : 0 < d) {q : ℝ → ℝ} (hc : ContinuousOn q (Ioi 0))
    (h0 : ∀ x, x ≤ d → q x = 0) : Continuous q := by
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_or_ge x d with h | h
  · have : q =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [Iio_mem_nhds h] with z hz
      exact h0 z (le_of_lt hz)
    exact continuousAt_const.congr this.symm
  · exact hc.continuousAt (Ioi_mem_nhds (hd.trans_le h))

lemma dg_cont {d : ℝ} (hd : 0 < d) : Continuous (dg d) := by
  refine cont_of hd ?_ (fun x hx => dg_lt hx)
  have h : ∀ x ∈ Ioi (0:ℝ), x ≠ 0 := fun x hx => ne_of_gt hx
  unfold dg
  refine ContinuousOn.sub (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
    (ContinuousOn.div (by fun_prop) (by fun_prop) ?_)
  · intro x hx; exact pow_ne_zero _ (h x hx)
  · intro x hx; exact pow_ne_zero _ (h x hx)

lemma g_cont {d : ℝ} (hd : 0 < d) : Continuous (g d) :=
  continuous_iff_continuousAt.2 fun x => (g_hasDeriv hd x).continuousAt

lemma w_cont {d : ℝ} (hd : 0 < d) : Continuous (w d) := by
  refine cont_of hd ?_ (fun x hx => w_lt hx)
  exact (g_cont hd).continuousOn.div continuousOn_id (fun x hx => ne_of_gt hx)

lemma raw_cont {d : ℝ} (hd : 0 < d) : Continuous (fun x => ra x * w d x) := by
  refine cont_of hd ?_ (fun x hx => by rw [w_lt hx, mul_zero])
  exact ra_cont.mul (w_cont hd).continuousOn

lemma k_cont {d : ℝ} (hd : 0 < d) : Continuous (k d) := by
  refine cont_of hd ?_ (fun x hx => k_lt hx)
  exact (ra_cont.mul (continuousOn_const.div continuousOn_id (fun x hx => ne_of_gt hx))).mul
    (w_cont hd).continuousOn

lemma int_of {d : ℝ} {q : ℝ → ℝ} (hc : Continuous q)
    (h0 : ∀ x, x ≤ d → q x = 0) (h1 : ∀ x, 1 ≤ x → q x = 0) : Integrable q := by
  refine hc.integrable_of_hasCompactSupport (HasCompactSupport.intro (isCompact_Icc (a := d) (b := 1)) ?_)
  intro x hx
  rcases lt_or_ge x d with h | h
  · exact h0 x h.le
  · refine h1 x (le_of_not_ge fun h' => hx ⟨h, h'⟩)

lemma k_int {d : ℝ} (hd : 0 < d) : Integrable (k d) :=
  int_of (k_cont hd) (fun _ h => k_lt h) (fun _ h => k_gt h)

lemma test_ok {d : ℝ} (hd : 0 < d) : ContDiff ℝ 1 (fun x => x * w d x) ∧
    HasCompactSupport (w d) ∧ tsupport (w d) ⊆ Ioi 0 := by
  have hs : Function.support (w d) ⊆ Icc d 1 := by
    intro x hx
    by_contra h
    apply hx
    rcases lt_or_ge x d with h' | h'
    · exact w_lt h'.le
    · exact w_gt (le_of_not_ge fun h'' => h ⟨h', h''⟩)
  refine ⟨?_, ?_, ?_⟩
  · have : (fun x => x * w d x) = g d := by
      funext x
      rcases eq_or_ne x 0 with h | h
      · subst h; rw [g_lt hd.le, zero_mul]
      · simp only [w]; field_simp
    rw [this, contDiff_one_iff_deriv]
    refine ⟨fun x => (g_hasDeriv hd x).differentiableAt, ?_⟩
    have : deriv (g d) = dg d := funext fun x => (g_hasDeriv hd x).deriv
    rw [this]
    exact dg_cont hd
  · exact HasCompactSupport.of_support_subset_isCompact isCompact_Icc hs
  · refine (closure_minimal hs isClosed_Icc).trans ?_
    exact fun x hx => hd.trans_le hx.1

lemma op_eq {d : ℝ} (hd : 0 < d) {x : ℝ} (hx : 0 < x) :
    growthFragOp (fun x => x) ra rb (w d) x
      = -dg d x - ra x * w d x + ∫ y in Ioi x, k d y := by
  have h1 : (fun x => x * w d x) = g d := by
    funext x
    rcases eq_or_ne x 0 with h | h
    · subst h; rw [g_lt hd.le, zero_mul]
    · simp only [w]; field_simp
  unfold growthFragOp
  rw [h1, (g_hasDeriv hd x).deriv]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro y hy
  have : 0 < x ∧ x < y := ⟨hx, hy⟩
  simp only [rb, this, and_self, if_true, k]

end GF

namespace GF
open MeasureTheory Set Filter Topology OMA.S_arxiv_2201_04832_c2

/-- Bounds for the test function in the variable `s = √x`. -/
lemma dg_bounds {d x s : ℝ} (hd : 0 < d) (hs : 0 < s) (hx : x = s ^ 2) (hx1 : x ≤ 1) :
    ∃ p q : ℝ, 0 ≤ p ∧ p ≤ 1 ∧ 0 ≤ q ∧ q ≤ 1 ∧ g d x = p ^ 2 * q ^ 2 ∧ -2 ≤ dg d x ∧
      ∃ e : ℝ, 0 ≤ e ∧ e ≤ 1 ∧ dg d x * s ^ 2 ≤ 2 * p * e * q ^ 2 := by
  have hx0 : 0 < x := by rw [hx]; positivity
  have hq : max (1 - x) 0 = 1 - x := max_eq_left (by linarith)
  rcases le_total x d with h | h
  · exact ⟨0, 0, le_rfl, zero_le_one, le_rfl, zero_le_one, by rw [g_lt h]; ring,
      by rw [dg_lt h]; norm_num, 0, le_rfl, zero_le_one, by rw [dg_lt h]; simp⟩
  · have hp : max (x - d) 0 = x - d := max_eq_left (by linarith)
    have hpx : 0 ≤ (x - d) / x := div_nonneg (by linarith) hx0.le
    have hpx1 : (x - d) / x ≤ 1 := by rw [div_le_one hx0]; linarith
    have hdx : 0 ≤ d / x := by positivity
    have hdx1 : d / x ≤ 1 := by rw [div_le_one hx0]; exact h
    have e1 : dg d x = 2 * ((x - d) / x) * (d / x) * (1 - x) ^ 2 / x
        - 2 * ((x - d) / x) ^ 2 * (1 - x) := by
      simp only [dg, hp, hq]
      field_simp
      ring
    refine ⟨(x - d) / x, 1 - x, hpx, hpx1, by linarith, by linarith, ?_, ?_, d / x, hdx, hdx1, ?_⟩
    · simp only [g, hp, hq]
      field_simp
    · rw [e1]
      have h1 : 0 ≤ 2 * ((x - d) / x) * (d / x) * (1 - x) ^ 2 / x := by positivity
      have h2 : ((x - d) / x) ^ 2 ≤ 1 := pow_le_one₀ hpx hpx1
      have h3 : ((x - d) / x) ^ 2 * (1 - x) ≤ 1 := mul_le_one₀ h2 (by linarith) (by linarith)
      linarith
    · rw [← hx, e1, sub_mul, div_mul_cancel₀ _ hx0.ne']
      have h1 : 0 ≤ 2 * ((x - d) / x) ^ 2 * (1 - x) * x :=
        mul_nonneg (mul_nonneg (by positivity) (by linarith)) hx0.le
      linarith

/-- Comparison function for the gain term. -/
noncomputable def H (d y : ℝ) : ℝ := 4 / 3 * (g d y * ((√y)⁻¹) ^ 3) - 16 / 3 * (√y)⁻¹

lemma gain_lower {d x : ℝ} (hd : 0 < d) (hx : 0 < x) (hx1 : x ≤ 1) :
    H d x ≤ ∫ y in Ioi x, k d y := by
  have e : ∫ y in Ioi x, k d y = ∫ y in x..1, k d y := by
    rw [intervalIntegral.integral_of_le hx1]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self ?_
    intro y hy
    refine k_gt (le_of_not_ge fun h => hy.2 ⟨hy.1, h⟩)
  rw [e]
  have hder : ∀ y, 0 < y → HasDerivAt (fun y => -H d y)
      (-(4 / 3 * (dg d y * ((√y)⁻¹) ^ 3
        + g d y * (3 * ((√y)⁻¹) ^ 2 * (-(1 / (2 * √y)) / (√y) ^ 2)))
        - 16 / 3 * (-(1 / (2 * √y)) / (√y) ^ 2))) y := by
    intro y hy
    have h1 := (Real.hasDerivAt_sqrt hy.ne').inv (Real.sqrt_pos.2 hy).ne'
    have h2 : HasDerivAt (fun y => ((√y)⁻¹) ^ 3)
        (3 * ((√y)⁻¹) ^ 2 * (-(1 / (2 * √y)) / (√y) ^ 2)) y := by
      refine (h1.pow 3).congr_deriv ?_
      norm_num
    exact ((((g_hasDeriv hd y).mul h2).const_mul (4 / 3)).sub (h1.const_mul (16 / 3))).neg
  have key := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g := fun y => -H d y)
    (φ := k d) hx1 (fun y hy => (hder y (hx.trans_le hy.1)).continuousAt.continuousWithinAt)
    (fun y hy => (hder y (hx.trans hy.1)).hasDerivWithinAt)
    ((k_int hd).integrableOn) ?_
  · have h1 : H d 1 ≤ 0 := by
      simp only [H, g_gt (le_refl (1:ℝ)), Real.sqrt_one]; norm_num
    linarith
  · intro y hy
    have hy0 : 0 < y := hx.trans hy.1
    obtain ⟨s, hs, hys⟩ : ∃ s, 0 < s ∧ y = s ^ 2 :=
      ⟨√y, Real.sqrt_pos.2 hy0, (Real.sq_sqrt hy0.le).symm⟩
    obtain ⟨p, q, hp, hp1, hq, hq1, hg, hdg, -⟩ := dg_bounds hd hs hys hy.2.le
    have hsq : √y = s := by rw [hys, Real.sqrt_sq hs.le]
    have hg0 := g_nonneg d y
    simp only [k, ra, w, hsq]
    have e1 : (1 / s + y) * (2 / y) * (g d y / y) = 2 * g d y / s ^ 5 + 2 * g d y / s ^ 2 := by
      rw [show y = s ^ 2 from hys] 
      field_simp
    have e2 : -(4 / 3 * (dg d y * (s⁻¹) ^ 3 + g d y * (3 * (s⁻¹) ^ 2 * (-(1 / (2 * s)) / s ^ 2)))
        - 16 / 3 * (-(1 / (2 * s)) / s ^ 2))
        = 2 * g d y / s ^ 5 - 4 / 3 * (dg d y + 2) / s ^ 3 := by
      field_simp
      ring
    rw [e1, e2]
    have h1 : 0 ≤ 4 / 3 * (dg d y + 2) / s ^ 3 := by
      have : 0 ≤ dg d y + 2 := by linarith
      positivity
    have h2 : 0 ≤ 2 * g d y / s ^ 2 := by positivity
    linarith

lemma sub_ineq {d x l : ℝ} (hd : 0 < d) (hx : 0 < x) (hx1 : x ≤ 1) :
    l * w d x - (-dg d x - ra x * w d x + ∫ y in Ioi x, k d y) ≤ (13 + 2 * l ^ 2) * (√x)⁻¹ := by
  have h0 := gain_lower hd hx hx1
  obtain ⟨s, hs, hxs⟩ : ∃ s, 0 < s ∧ x = s ^ 2 :=
    ⟨√x, Real.sqrt_pos.2 hx, (Real.sq_sqrt hx.le).symm⟩
  obtain ⟨p, q, hp, hp1, hq, hq1, hg, hdg, e, he, he1, hdge⟩ := dg_bounds hd hs hxs hx1
  have hsq : √x = s := by rw [hxs, Real.sqrt_sq hs.le]
  have hs1 : s ≤ 1 := by
    by_contra h
    have : 1 < s ^ 2 := one_lt_pow₀ (not_le.1 h) two_ne_zero
    linarith
  suffices hh : l * w d x + dg d x + ra x * w d x - H d x ≤ (13 + 2 * l ^ 2) * (√x)⁻¹ by linarith
  simp only [H, ra, w, hsq, hg]
  rw [hxs] at *
  set G := p ^ 2 * q ^ 2 with hG
  have hG0 : 0 ≤ G := by positivity
  have hG1 : G ≤ 1 := mul_le_one₀ (pow_le_one₀ hp hp1) (by positivity) (pow_le_one₀ hq hq1)
  have hq2 : q ^ 2 ≤ 1 := pow_le_one₀ hq hq1
  have he2 : e ^ 2 ≤ 1 := pow_le_one₀ he he1
  have a1 : l * G * s ≤ G / 6 + 3 / 2 * l ^ 2 * s ^ 2 := by
    have h1 : 0 ≤ G * (1 / 6 * (1 - 3 * l * s) ^ 2) := by positivity
    have h2 : G * (l ^ 2 * s ^ 2) ≤ 1 * (l ^ 2 * s ^ 2) :=
      mul_le_mul_of_nonneg_right hG1 (by positivity)
    nlinarith
  have a2 : 2 * p * e * q ^ 2 * s ≤ G / 6 + 6 * s ^ 2 := by
    have h1 : 0 ≤ q ^ 2 * (1 / 6 * (p - 6 * e * s) ^ 2) := by positivity
    have h2 : q ^ 2 * e ^ 2 ≤ 1 := mul_le_one₀ hq2 (by positivity) he2
    have h3 : q ^ 2 * e ^ 2 * s ^ 2 ≤ 1 * s ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
    have h4 : q ^ 2 * (1 / 6 * (p - 6 * e * s) ^ 2)
        = G / 6 - 2 * p * e * q ^ 2 * s + 6 * (q ^ 2 * e ^ 2 * s ^ 2) := by rw [hG]; ring
    linarith
  have a3 : dg d (s ^ 2) * s ^ 2 * s ≤ 2 * p * e * q ^ 2 * s :=
    mul_le_mul_of_nonneg_right hdge hs.le
  have a4 : G * s ^ 3 ≤ s ^ 2 := by
    have h1 : G * s ≤ 1 := mul_le_one₀ hG1 hs.le hs1
    have h2 : G * s * s ^ 2 ≤ 1 * s ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
    nlinarith
  have hs3 : 0 < s ^ 3 := by positivity
  rw [← mul_le_mul_iff_left₀ hs3]
  have e1 : (l * (G / s ^ 2) + dg d (s ^ 2) + (1 / s + s ^ 2) * (G / s ^ 2)
      - (4 / 3 * (G * (s⁻¹) ^ 3) - 16 / 3 * s⁻¹)) * s ^ 3
      = l * G * s + dg d (s ^ 2) * s ^ 2 * s + G + G * s ^ 3 - 4 / 3 * G + 16 / 3 * s ^ 2 := by
    field_simp
    ring
  have e2 : (13 + 2 * l ^ 2) * s⁻¹ * s ^ 3 = (13 + 2 * l ^ 2) * s ^ 2 := by
    field_simp
  rw [e1, e2]
  have h5 : 0 ≤ l ^ 2 * s ^ 2 := by positivity
  nlinarith

end GF

namespace GF
open MeasureTheory Set Filter Topology OMA.S_arxiv_2201_04832_c2

lemma ae_pos (α : ℝ) : ∀ᵐ x ∂(momentMeasure α), 0 < x := by
  have h : ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))), 0 < x := ae_restrict_mem measurableSet_Ioi
  exact (withDensity_absolutelyContinuous _ _).ae_le h

lemma dens_meas (α : ℝ) : Measurable (fun x : ℝ => ENNReal.ofReal ((1 + x) ^ α)) := by
  fun_prop

lemma int_mu {α : ℝ} (hα : 0 ≤ α) {F : ℝ → ℝ} (hF : IntegrableOn F (Ioc 0 1))
    (h1 : ∀ x, 1 < x → F x = 0) : Integrable F (momentMeasure α) := by
  unfold momentMeasure
  rw [integrable_withDensity_iff_integrable_smul' (dens_meas α) (by simp)]
  have h2 : IntegrableOn F (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ))]
    refine hF.union ?_
    exact (integrableOn_zero).congr_fun (fun x hx => (h1 x hx).symm) measurableSet_Ioi
  refine Integrable.mono' (h2.norm.const_mul (2 ^ α)) ?_ ?_
  · exact ((dens_meas α).ennreal_toReal.aestronglyMeasurable).smul h2.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : (0:ℝ) < x := hx
    have h3 : 0 ≤ (1 + x) ^ α := Real.rpow_nonneg (by linarith) _
    rw [ENNReal.toReal_ofReal h3, norm_smul, Real.norm_of_nonneg h3]
    rcases le_or_gt x 1 with h | h
    · refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact Real.rpow_le_rpow (by linarith) (by linarith) hα
    · simp [h1 x h]

/-- The image of the test function under the operator, cut to `(0,1]`. -/
noncomputable def Aw (d x : ℝ) : ℝ :=
  if 1 < x then 0 else -dg d x - ra x * w d x + ∫ y in Ioi x, k d y

lemma Aw_int {α d : ℝ} (hα : 0 ≤ α) (hd : 0 < d) : Integrable (Aw d) (momentMeasure α) := by
  refine int_mu hα ?_ (fun x hx => by simp [Aw, hx])
  have h1 : IntegrableOn (fun x => -dg d x - ra x * w d x + ∫ y in Ioi x, k d y) (Ioc 0 1) := by
    refine Integrable.add ?_ ?_
    · have : Continuous (fun x => -dg d x - ra x * w d x) := (dg_cont hd).neg.sub (raw_cont hd)
      exact this.integrableOn_Ioc
    · have : Antitone (fun x => ∫ y in Ioi x, k d y) := by
        intro x y hxy
        refine setIntegral_mono_set (k_int hd).integrableOn
          (ae_of_all _ fun z => k_nonneg hd z) ?_
        exact (Ioi_subset_Ioi hxy).eventuallyLE
      exact ((this.antitoneOn _).integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
  refine h1.congr_fun ?_ measurableSet_Ioc
  intro x hx
  simp [Aw, not_lt.2 hx.2]

lemma Aw_eq {d x : ℝ} (hd : 0 < d) (hx : 0 < x) :
    Aw d x = growthFragOp (fun x => x) ra rb (w d) x := by
  rw [op_eq hd hx]
  unfold Aw
  split_ifs with h
  · rw [dg_gt h.le, w_gt h.le]
    have : ∫ y in Ioi x, k d y = ∫ y in Ioi x, (0:ℝ) :=
      setIntegral_congr_fun measurableSet_Ioi (fun y hy => k_gt (h.le.trans (le_of_lt hy)))
    rw [this]; simp
  · rfl

/-- The fixed majorant. -/
noncomputable def maj (l x : ℝ) : ℝ := if 1 < x then 0 else (13 + 2 * l ^ 2) * (√x)⁻¹

lemma maj_int {α : ℝ} (hα : 0 ≤ α) (l : ℝ) : Integrable (maj l) (momentMeasure α) := by
  refine int_mu hα ?_ (fun x hx => by simp [maj, hx])
  have h1 : IntervalIntegrable (fun x : ℝ => x ^ (-(1/2) : ℝ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at h1
  refine (Integrable.const_mul h1 (13 + 2 * l ^ 2)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hx0 : 0 < x := hx.1
  simp only [maj, not_lt.2 hx.2, if_false]
  rw [Real.rpow_neg hx0.le, Real.sqrt_eq_rpow]

lemma w_int {α d : ℝ} (hα : 0 ≤ α) (hd : 0 < d) : Integrable (w d) (momentMeasure α) :=
  int_mu hα (w_cont hd).integrableOn_Ioc (fun x hx => w_gt hx.le)

lemma w_large {α : ℝ} (hα : 0 ≤ α) (N : ℝ) (hN : 0 ≤ N) : ∃ d : ℝ, 0 < d ∧
    N ≤ ∫ x, w d x ∂(momentMeasure α) := by
  set d : ℝ := Real.exp (-(16 * N)) / 4 with hd
  have hd0 : 0 < d := by positivity
  have hd1 : 2 * d ≤ 1 / 2 := by
    have : Real.exp (-(16 * N)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    rw [hd]; linarith
  refine ⟨d, hd0, ?_⟩
  unfold momentMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (dens_meas α) (by simp)]
  have hi := w_int hα hd0
  unfold momentMeasure at hi
  rw [integrable_withDensity_iff_integrable_smul' (dens_meas α) (by simp)] at hi
  have hsub : Ioc (2 * d) (1 / 2) ⊆ Ioi 0 := fun x hx =>
    (show (0:ℝ) < x from lt_trans (by positivity) hx.1)
  have hnn : ∀ᵐ x ∂(volume.restrict (Ioi (0:ℝ))),
      0 ≤ (ENNReal.ofReal ((1 + x) ^ α)).toReal • w d x :=
    ae_of_all _ fun x => mul_nonneg ENNReal.toReal_nonneg (w_nonneg hd0 x)
  refine le_trans ?_ (setIntegral_mono_set hi hnn hsub.eventuallyLE)
  have h0 : (0:ℝ) ∉ uIcc (2 * d) (1 / 2) := by
    rw [uIcc_of_le hd1]
    intro h
    linarith [h.1]
  have e1 : ∫ x in Ioc (2 * d) (1 / 2), 1 / 16 * x⁻¹ = N := by
    rw [← intervalIntegral.integral_of_le hd1, intervalIntegral.integral_const_mul, integral_inv h0]
    have : (1 / 2) / (2 * d) = Real.exp (16 * N) := by
      rw [hd, Real.exp_neg]
      have := Real.exp_pos (16 * N)
      field_simp
      norm_num
    rw [this, Real.log_exp]
    ring
  rw [← e1]
  refine setIntegral_mono_on ?_ (IntegrableOn.mono_set hi hsub) measurableSet_Ioc ?_
  · have : IntervalIntegrable (fun x : ℝ => 1 / 16 * x⁻¹) volume (2 * d) (1 / 2) :=
      (intervalIntegrable_inv_iff.2 (Or.inr h0)).const_mul _
    rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le hd1] at this
  · intro x hx
    have hx0 : 0 < x := hsub hx
    have h1 : 1 ≤ (1 + x) ^ α := Real.one_le_rpow (by linarith) hα
    rw [ENNReal.toReal_ofReal (by linarith), smul_eq_mul]
    have h2 : 1 / 16 * x⁻¹ ≤ w d x := by
      have hp : max (x - d) 0 = x - d := max_eq_left (by linarith [hx.1])
      have hq : max (1 - x) 0 = 1 - x := max_eq_left (by linarith [hx.2])
      have h3 : 1 / 2 ≤ (x - d) / x := by rw [le_div_iff₀ hx0]; linarith [hx.1]
      have h4 : 1 / 2 ≤ 1 - x := by linarith [hx.2]
      have h5 : w d x = (((x - d) / x) * (1 - x)) ^ 2 * x⁻¹ := by
        simp only [w, g, hp, hq]
        field_simp
      rw [h5]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      have h6 : 1 / 2 * (1 / 2) ≤ ((x - d) / x) * (1 - x) :=
        mul_le_mul h3 h4 (by norm_num) (by linarith)
      nlinarith
    calc _ ≤ 1 * w d x := by rw [one_mul]; exact h2
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (w_nonneg hd0 x)

lemma no_semigroup {α : ℝ} (hα : 1 < α) :
    ¬ ∃ V : ℝ → X α →L[ℝ] X α, IsGrowthFragSemigroup α (fun x => x) ra rb V := by
  rintro ⟨V, hV⟩
  have hα0 : 0 ≤ α := by linarith
  obtain ⟨l, hl, C, hC, hcore⟩ := core hV
  set F : X α := (maj_int hα0 l).toL1 (maj l) with hF
  obtain ⟨d, hd, hdN⟩ := w_large hα0 (C * ‖F‖ + 1) (by positivity)
  set U : X α := (w_int hα0 hd).toL1 (w d) with hU
  set W : X α := (Aw_int hα0 hd).toL1 (Aw d) with hW
  have eU : U =ᵐ[momentMeasure α] w d := Integrable.coeFn_toL1 _
  have eW : W =ᵐ[momentMeasure α] Aw d := Integrable.coeFn_toL1 _
  have eF : F =ᵐ[momentMeasure α] maj l := Integrable.coeFn_toL1 _
  have eW' : W =ᵐ[momentMeasure α] growthFragOp (fun x => x) ra rb (w d) := by
    filter_upwards [eW, ae_pos α] with x h1 h2
    rw [h1, Aw_eq hd h2]
  obtain ⟨t1, t2, t3⟩ := test_ok hd
  have hgen := hV.generator (w d) t1 t2 t3 U W eU eW'
  have hU0 : 0 ≤ U := by
    rw [← Lp.coeFn_nonneg]
    filter_upwards [eU] with x h1
    rw [h1]; exact w_nonneg hd x
  have hle : l • U - W ≤ F := by
    rw [← Lp.coeFn_le]
    filter_upwards [eU, eW, eF, ae_pos α, Lp.coeFn_sub (l • U) W, Lp.coeFn_smul l U]
      with x h1 h2 h3 h4 h5 h6
    rw [h5, Pi.sub_apply, h6, Pi.smul_apply, h1, h2, h3, smul_eq_mul]
    unfold Aw maj
    split_ifs with h
    · rw [w_gt h.le]; simp
    · exact sub_ineq hd h4 (not_lt.1 h)
  have h1 := hcore U W F hU0 hgen hle
  have h2 : ‖U‖ = ∫ x, w d x ∂(momentMeasure α) := by
    rw [L1.norm_eq_integral_norm]
    refine integral_congr_ae ?_
    filter_upwards [eU] with x h1
    rw [h1, Real.norm_of_nonneg (w_nonneg hd x)]
  linarith

end GF

theorem OMA.solution : type_of% @OMA.S_arxiv_2201_04832_c2.main :=
  ⟨fun x => x, GF.ra, GF.rb, fun _ hα => ⟨GF.hyp hα, GF.no_semigroup hα⟩⟩

