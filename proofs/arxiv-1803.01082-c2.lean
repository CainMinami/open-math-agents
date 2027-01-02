import OMAStatements.S_arxiv_1803_01082_c2
import Mathlib
open MeasureTheory Filter Topology Set
namespace WF

open OMA.S_arxiv_1803_01082_c2



noncomputable def bb (B θ s : ℝ) : ℝ := B - s + (1 - θ) * max s 0
noncomputable def BB (B θ s : ℝ) : ℝ := B * s - s ^ 2 / 2 + (1 - θ) * ((max s 0) ^ 2 / 2)

theorem bb_cont (B θ : ℝ) : Continuous (bb B θ) := by unfold bb; fun_prop
theorem BB_cont (B θ : ℝ) : Continuous (BB B θ) := by unfold BB; fun_prop

theorem max_sq_deriv (s : ℝ) : HasDerivAt (fun s : ℝ => (max s 0) ^ 2 / 2) (max s 0) s := by
  rcases lt_trichotomy s 0 with h | h | h
  · rw [max_eq_right h.le]
    refine (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with t ht
    simp [max_eq_right (le_of_lt (mem_Iio.1 ht))]
  · subst h
    rw [max_self, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := (0 : ℝ))]
    refine HasDerivWithinAt.union ?_ ?_
    · refine (hasDerivWithinAt_const (0 : ℝ) _ (0 : ℝ)).congr ?_ (by simp)
      intro t ht; simp [max_eq_right (mem_Iic.1 ht)]
    · have : HasDerivAt (fun t : ℝ => t ^ 2 / 2) 0 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).pow 2).div_const 2
      refine this.hasDerivWithinAt.congr ?_ (by simp)
      intro t ht; simp [max_eq_left (mem_Ici.1 ht)]
  · rw [max_eq_left h.le]
    have : HasDerivAt (fun t : ℝ => t ^ 2 / 2) s s := by
      have := ((hasDerivAt_id s).pow 2).div_const 2
      simpa using this
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with t ht
    simp [max_eq_left (le_of_lt (mem_Ioi.1 ht))]

theorem BB_deriv (B θ s : ℝ) : HasDerivAt (BB B θ) (bb B θ s) s := by
  have h1 := ((hasDerivAt_id s).const_mul B).sub (((hasDerivAt_id s).pow 2).div_const 2)
  have := h1.add ((max_sq_deriv s).const_mul (1 - θ))
  exact this.congr_deriv (by simp [bb])

theorem key (B θ : ℝ) (ν : Measure ℝ)
    (H : ∀ g : ℝ → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      ∫ s, (deriv g s + bb B θ s * g s) ∂ν = 0)
    (φ : ℝ → ℝ) (hφ : Continuous φ) (hc : HasCompactSupport φ) (h0 : ∫ s, φ s = 0) :
    ∫ s, Real.exp (-BB B θ s) * φ s ∂ν = 0 := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ)
  have hz : ∀ t, R < |t| → φ t = 0 := by
    intro t ht
    by_contra hne
    have := hR (subset_tsupport _ (Function.mem_support.2 hne))
    simp [Metric.mem_closedBall] at this
    linarith
  set k : ℝ → ℝ := fun s => ∫ t in (-(R+1))..s, φ t with hk
  have hkd : ∀ s, HasDerivAt k (φ s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hφ.intervalIntegrable _ _)
      (hφ.stronglyMeasurableAtFilter _ _) hφ.continuousAt
  have hkz : ∀ s, R + 1 < |s| → k s = 0 := by
    intro s hs
    rcases le_or_gt 0 s with h | h
    · rw [abs_of_nonneg h] at hs
      rw [← h0]
      apply intervalIntegral.integral_eq_integral_of_support_subset
      intro t ht
      by_contra hn
      apply ht
      apply hz
      simp only [mem_Ioc, not_and_or, not_lt, not_le] at hn
      rcases hn with hn | hn
      · have := neg_abs_le t; have := abs_nonneg t
        by_contra hq; linarith
      · have := le_abs_self t; linarith
    · rw [abs_of_neg h] at hs
      have : ∀ t ∈ uIcc (-(R+1)) s, φ t = 0 := by
        intro t ht
        apply hz
        have h1 := ht.2
        have h2 : t ≤ -(R+1) := h1.trans (max_le le_rfl (by linarith))
        have := neg_abs_le t
        linarith
      simp only [hk]
      rw [intervalIntegral.integral_congr (g := fun _ => 0) this]; simp
  have hkc : HasCompactSupport k := by
    apply HasCompactSupport.intro (isCompact_closedBall (0:ℝ) (R+1))
    intro x hx
    apply hkz
    simpa [Metric.mem_closedBall] using hx
  have hed : ∀ s, HasDerivAt (fun s => Real.exp (-BB B θ s))
      (Real.exp (-BB B θ s) * -(bb B θ s)) s := fun s => (BB_deriv B θ s).neg.exp
  have hgd : ∀ s, HasDerivAt (fun s => Real.exp (-BB B θ s) * k s)
      (Real.exp (-BB B θ s) * -(bb B θ s) * k s + Real.exp (-BB B θ s) * φ s) s :=
    fun s => (hed s).mul (hkd s)
  have hcB := BB_cont B θ
  have hcb := bb_cont B θ
  have hkcont : Continuous k := continuous_iff_continuousAt.2 fun s => (hkd s).continuousAt
  have hd : deriv (fun s => Real.exp (-BB B θ s) * k s) = fun s =>
      (Real.exp (-BB B θ s) * -(bb B θ s) * k s + Real.exp (-BB B θ s) * φ s) :=
    funext fun s => (hgd s).deriv
  have := H (fun s => Real.exp (-BB B θ s) * k s) (by
    rw [contDiff_one_iff_deriv]
    refine ⟨fun s => (hgd s).differentiableAt, ?_⟩
    rw [hd]; fun_prop) hkc.mul_left
  rw [← this]
  congr 1
  ext s
  rw [hd]; ring

theorem dens (B θ : ℝ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (H : ∀ g : ℝ → ℝ, ContDiff ℝ 1 g → HasCompactSupport g →
      ∫ s, (deriv g s + bb B θ s * g s) ∂ν = 0) :
    ∃ c : ℝ, 0 ≤ c ∧ ν = volume.withDensity (fun s => ENNReal.ofReal (c * Real.exp (BB B θ s))) := by
  have hcB := BB_cont B θ
  let χ : ContDiffBump (0:ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hχ : 0 < ∫ s, χ s := χ.integral_pos
  set I := ∫ s, χ s with hI
  set c := (∫ s, Real.exp (-BB B θ s) * χ s ∂ν) / I with hc
  have hc0 : 0 ≤ c := div_nonneg (integral_nonneg fun s =>
    mul_nonneg (Real.exp_pos _).le χ.nonneg) hχ.le
  have hf : Continuous (fun s => c * Real.exp (BB B θ s)) := by fun_prop
  refine ⟨c, hc0, ?_⟩
  have : IsLocallyFiniteMeasure
      (volume.withDensity (fun s => ENNReal.ofReal (c * Real.exp (BB B θ s)))) := 
    IsLocallyFiniteMeasure.withDensity_ofReal hf
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro ψ
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  simp only [smul_eq_mul]
  have e1 : ∀ s, (ENNReal.ofReal (c * Real.exp (BB B θ s))).toReal = c * Real.exp (BB B θ s) :=
    fun s => ENNReal.toReal_ofReal (by positivity)
  simp only [e1]
  have hψ : Continuous ψ := ψ.continuous
  have hψc : HasCompactSupport ψ := ψ.hasCompactSupport
  set φ : ℝ → ℝ := fun s => Real.exp (BB B θ s) * ψ s with hφd
  have hφ : Continuous φ := by fun_prop
  have hφc : HasCompactSupport φ := hψc.mul_left
  set J := ∫ s, φ s with hJ
  have hiχ : Integrable (fun s => χ s) := χ.continuous.integrable_of_hasCompactSupport χ.hasCompactSupport
  have hiφ : Integrable φ := hφ.integrable_of_hasCompactSupport hφc
  have := key B θ ν H (fun s => φ s - (J / I) * χ s)
    (hφ.sub (continuous_const.mul χ.continuous)) (hφc.sub (χ.hasCompactSupport.mul_left)) (by
      rw [integral_sub hiφ (hiχ.const_mul _), integral_const_mul, ← hI, ← hJ]
      field_simp; ring)
  have e2 : ∀ s, Real.exp (-BB B θ s) * (φ s - (J / I) * χ s)
      = ψ s - (J/I) * (Real.exp (-BB B θ s) * χ s) := by
    intro s
    have : Real.exp (-BB B θ s) * Real.exp (BB B θ s) = 1 := by rw [← Real.exp_add]; simp
    simp only [hφd]
    linear_combination ψ s * this
  simp only [e2] at this
  have hi3 : Integrable (fun s => Real.exp (-BB B θ s) * χ s) ν :=
    (Continuous.mul (by fun_prop) χ.continuous).integrable_of_hasCompactSupport
      (χ.hasCompactSupport.mul_left (f := fun s => Real.exp (-BB B θ s)))
  rw [integral_sub (hψ.integrable_of_hasCompactSupport hψc) (hi3.const_mul _),
    integral_const_mul] at this
  have e3 : ∫ x, c * Real.exp (BB B θ x) * ψ x = c * J := by
    rw [hJ, ← integral_const_mul]; congr 1; ext s; simp only [hφd]; ring
  rw [e3, hc]
  have : ∫ s, ψ s ∂ν = J / I * ∫ s, Real.exp (-BB B θ s) * χ s ∂ν := by linarith
  rw [this]; ring

theorem tail (B θ : ℝ) (hθ : 0 < θ) (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (c : ℝ) (hc : 0 ≤ c)
    (h : ν = volume.withDensity (fun s => ENNReal.ofReal (c * Real.exp (BB B θ s)))) :
    Tendsto (fun x : ℝ => Real.log (ν (Ioi x)).toReal / x ^ 2) atTop (𝓝 (-θ / 2)) := by
  have hcB := BB_cont B θ
  have hpos : 0 < c := by
    refine lt_of_le_of_ne hc fun h0 => ?_
    have h1 : ν univ = 1 := measure_univ
    rw [h, ← h0] at h1; simp at h1
  have hBB : ∀ s, 0 ≤ s → BB B θ s = B * s - θ * s ^ 2 / 2 := by
    intro s hs; unfold BB; rw [max_eq_left hs]; ring
  have hup : ∀ x, 0 < x → (ν (Ioi x)).toReal ≤ Real.exp (B * x - θ * x ^ 2 / 2) := by
    intro x hx
    have : ν (Ioi x) ≤ ENNReal.ofReal (Real.exp (B * x - θ * x ^ 2 / 2)) * ν (Ioi 0) := by
      conv_lhs => rw [h]
      conv_rhs => rw [h]
      rw [withDensity_apply _ measurableSet_Ioi, withDensity_apply _ measurableSet_Ioi,
        ← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_add_left_eq_self _ x]
      apply lintegral_mono
      intro t
      by_cases ht : 0 < t
      · simp only [indicator, mem_Ioi, lt_add_iff_pos_right, ht, if_true]
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
        apply ENNReal.ofReal_le_ofReal
        rw [mul_left_comm, ← Real.exp_add]
        apply mul_le_mul_of_nonneg_left _ hc
        apply Real.exp_le_exp.2
        rw [hBB _ (by linarith), hBB _ ht.le]
        nlinarith [mul_pos (mul_pos hθ hx) ht]
      · simp [indicator, ht]
    have h2 : ν (Ioi x) ≤ ENNReal.ofReal (Real.exp (B * x - θ * x ^ 2 / 2)) :=
      this.trans (by simpa using mul_le_mul_right prob_le_one _)
    exact ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le h2
  have hlo : ∀ x, 0 < x →
      c * Real.exp (-|B| * (x+1) - θ * (x+1) ^ 2 / 2) ≤ (ν (Ioi x)).toReal := by
    intro x hx
    rw [← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _)]
    conv_rhs => rw [h]
    rw [withDensity_apply _ measurableSet_Ioi]
    calc ENNReal.ofReal (c * Real.exp (-|B| * (x+1) - θ * (x+1) ^ 2 / 2))
        = ∫⁻ s in Ioc x (x+1), ENNReal.ofReal (c * Real.exp (-|B| * (x+1) - θ * (x+1) ^ 2 / 2)) := by
          simp
      _ ≤ ∫⁻ s in Ioc x (x+1), ENNReal.ofReal (c * Real.exp (BB B θ s)) := by
          apply setLIntegral_mono' measurableSet_Ioc
          intro s hs
          apply ENNReal.ofReal_le_ofReal
          apply mul_le_mul_of_nonneg_left _ hc
          apply Real.exp_le_exp.2
          have hs0 : 0 < s := hx.trans hs.1
          rw [hBB _ hs0.le]
          have h1 : s ^ 2 ≤ (x+1)^2 := by nlinarith [hs.2]
          have h2 : -|B| * (x+1) ≤ B * s := by
            nlinarith [neg_abs_le B, hs.2, abs_nonneg B, mul_le_mul_of_nonneg_left hs.2 (abs_nonneg B),
              mul_le_mul_of_nonneg_right (neg_abs_le B) hs0.le]
          nlinarith [mul_le_mul_of_nonneg_left h1 hθ.le]
      _ ≤ _ := lintegral_mono_set Ioc_subset_Ioi_self
  have hinv : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have L1 : Tendsto (fun x : ℝ => B * x⁻¹ - θ / 2) atTop (𝓝 (-θ / 2)) := by
    have := (hinv.const_mul B).sub_const (θ/2)
    convert this using 2; ring
  have L2 : Tendsto (fun x : ℝ => Real.log c * x⁻¹ ^ 2 - |B| * (x⁻¹ + x⁻¹ ^ 2)
      - θ / 2 * (1 + x⁻¹) ^ 2) atTop (𝓝 (-θ / 2)) := by
    have := (((hinv.pow 2).const_mul (Real.log c)).sub ((hinv.add (hinv.pow 2)).const_mul |B|)).sub
      (((hinv.const_add 1).pow 2).const_mul (θ/2))
    convert this using 2; ring
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' L2 L1 ?_ ?_
  · filter_upwards [Ioi_mem_atTop (0:ℝ)] with x hx
    have hx : 0 < x := hx
    have h1 := Real.log_le_log (by positivity) (hlo x hx)
    rw [Real.log_mul hpos.ne' (Real.exp_pos _).ne', Real.log_exp] at h1
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) h1
    field_simp; ring
  · filter_upwards [Ioi_mem_atTop (0:ℝ)] with x hx
    have hx : 0 < x := hx
    have h0 : 0 < (ν (Ioi x)).toReal := lt_of_lt_of_le (by positivity) (hlo x hx)
    have h1 := Real.log_le_log h0 (hup x hx)
    rw [Real.log_exp] at h1
    rw [div_le_iff₀ (by positivity)]
    refine h1.trans (le_of_eq ?_)
    field_simp


theorem genprod (B θ p : ℝ) (u u1 u2 v v1 v2 : ℝ → ℝ)
    (hu : ∀ s, HasDerivAt u (u1 s) s) (hu1 : ∀ s, HasDerivAt u1 (u2 s) s)
    (hv : ∀ s, HasDerivAt v (v1 s) s) (hv1 : ∀ s, HasDerivAt v1 (v2 s) s) (y : ℝ × ℝ) :
    generator B θ p 1 1 (fun y => u (y.1 + y.2) * v ((1 - p) * y.1 - p * y.2)) y =
      (u2 (y.1 + y.2) + bb B θ (y.1 + y.2) * u1 (y.1 + y.2)) * v ((1 - p) * y.1 - p * y.2)
      + u (y.1 + y.2) * (p * (1 - p) * v2 ((1 - p) * y.1 - p * y.2)
          - ((1 - p) * y.1 - p * y.2) * v1 ((1 - p) * y.1 - p * y.2)) := by
  have a1 : ∀ x z : ℝ, HasDerivAt (fun t => t + z) 1 x := fun x z => (hasDerivAt_id x).add_const z
  have a2 : ∀ x z : ℝ, HasDerivAt (fun t => (1 - p) * t - p * z) (1 - p) x := fun x z => by
    simpa using ((hasDerivAt_id x).const_mul (1 - p)).sub_const (p * z)
  have b1 : ∀ x z : ℝ, HasDerivAt (fun t => x + t) 1 z := fun x z => (hasDerivAt_id z).const_add x
  have b2 : ∀ x z : ℝ, HasDerivAt (fun t => (1 - p) * x - p * t) (-p) z := fun x z => by
    simpa using ((hasDerivAt_id z).const_mul p).const_sub ((1 - p) * x)
  have A : ∀ (u u1 v v1 : ℝ → ℝ) (_ : ∀ s, HasDerivAt u (u1 s) s)
      (_ : ∀ s, HasDerivAt v (v1 s) s) (x z : ℝ),
      HasDerivAt (fun t => u (t + z) * v ((1 - p) * t - p * z))
        (u1 (x + z) * v ((1 - p) * x - p * z) + u (x + z) * (v1 ((1 - p) * x - p * z) * (1 - p))) x := by
    intro u u1 v v1 h1 h2 x z
    have := ((h1 (x + z)).comp x (a1 x z)).mul ((h2 ((1 - p) * x - p * z)).comp x (a2 x z))
    exact this.congr_deriv (by simp only [Function.comp]; ring)
  have C : ∀ (u u1 v v1 : ℝ → ℝ) (_ : ∀ s, HasDerivAt u (u1 s) s)
      (_ : ∀ s, HasDerivAt v (v1 s) s) (x z : ℝ),
      HasDerivAt (fun t => u (x + t) * v ((1 - p) * x - p * t))
        (u1 (x + z) * v ((1 - p) * x - p * z) + u (x + z) * (v1 ((1 - p) * x - p * z) * (-p))) z := by
    intro u u1 v v1 h1 h2 x z
    have := ((h1 (x + z)).comp z (b1 x z)).mul ((h2 ((1 - p) * x - p * z)).comp z (b2 x z))
    exact this.congr_deriv (by simp only [Function.comp]; ring)
  have P1 : partialOne (fun y => u (y.1 + y.2) * v ((1 - p) * y.1 - p * y.2)) = fun y =>
      u1 (y.1 + y.2) * v ((1 - p) * y.1 - p * y.2)
        + (1 - p) * (u (y.1 + y.2) * v1 ((1 - p) * y.1 - p * y.2)) := by
    funext y; unfold partialOne; rw [(A u u1 v v1 hu hv y.1 y.2).deriv]; ring
  have P2 : partialTwo (fun y => u (y.1 + y.2) * v ((1 - p) * y.1 - p * y.2)) = fun y =>
      u1 (y.1 + y.2) * v ((1 - p) * y.1 - p * y.2)
        + (-p) * (u (y.1 + y.2) * v1 ((1 - p) * y.1 - p * y.2)) := by
    funext y; unfold partialTwo; rw [(C u u1 v v1 hu hv y.1 y.2).deriv]; ring
  unfold generator
  rw [P1, P2]
  unfold partialOne partialTwo
  dsimp only
  rw [((A u1 u2 v v1 hu1 hv y.1 y.2).fun_add ((A u u1 v1 v2 hu hv1 y.1 y.2).const_mul (1 - p))).deriv,
    ((C u1 u2 v v1 hu1 hv y.1 y.2).fun_add ((C u u1 v1 v2 hu hv1 y.1 y.2).const_mul (-p))).deriv]
  unfold driftOne driftTwo bb
  ring

theorem bdd (f : ℝ → ℝ) (hf : Continuous f) (hc : HasCompactSupport f) : ∃ C, 0 ≤ C ∧ ∀ x, |f x| ≤ C := by
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuous hf
  exact ⟨C, (norm_nonneg _).trans (hC 0), hC⟩

theorem mulb {x y a b : ℝ} (h1 : |x| ≤ a) (h2 : |y| ≤ b) : |x * y| ≤ a * b := by
  rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
theorem addb {x y a b : ℝ} (h1 : |x| ≤ a) (h2 : |y| ≤ b) : |x + y| ≤ a + b :=
  (abs_add_le _ _).trans (add_le_add h1 h2)

theorem reduce (B θ p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (υ : Measure (ℝ × ℝ)) [IsProbabilityMeasure υ]
    (H : IsInvariant B θ p 1 1 υ) (g : ℝ → ℝ) (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g) :
    ∫ y, (deriv g (y.1 + y.2) + bb B θ (y.1 + y.2) * g (y.1 + y.2)) ∂υ = 0 := by
  have hgcont : Continuous g := hg.continuous
  have hg'c : Continuous (deriv g) := hg.continuous_deriv le_rfl
  have hgd : ∀ s, HasDerivAt g (deriv g s) s := fun s =>
    (hg.differentiable one_ne_zero s).hasDerivAt
  have hbc := bb_cont B θ
  let χ : ContDiffBump (0:ℝ) := ⟨1, 2, by norm_num, by norm_num⟩
  have hχ2 : ContDiff ℝ 2 χ := χ.contDiff
  have hχc := χ.hasCompactSupport
  have hχ1 : ContDiff ℝ 1 (deriv χ) := by
    have : ContDiff ℝ (1 + 1) χ := by convert hχ2 using 1; norm_num
    exact (contDiff_succ_iff_deriv.1 this).2.2
  set X1 := deriv χ with hX1
  set X2 := deriv X1 with hX2
  have cX1 : Continuous X1 := hχ1.continuous
  have cX2 : Continuous X2 := hχ1.continuous_deriv le_rfl
  have dX : ∀ s, HasDerivAt χ (X1 s) s := fun s => (hχ2.differentiable two_ne_zero s).hasDerivAt
  have dX1 : ∀ s, HasDerivAt X1 (X2 s) s := fun s => (hχ1.differentiable one_ne_zero s).hasDerivAt
  set G : ℝ → ℝ := fun s => ∫ t in (0:ℝ)..s, g t with hG
  have dG : ∀ s, HasDerivAt G (g s) s := fun s =>
    intervalIntegral.integral_hasDerivAt_right (hgcont.intervalIntegrable _ _)
      (hgcont.stronglyMeasurableAtFilter _ _) hgcont.continuousAt
  have GC : ContDiff ℝ 2 G := by
    have : ContDiff ℝ (1 + 1) G := contDiff_succ_iff_deriv.2
      ⟨fun s => (dG s).differentiableAt, by simp, by
        rw [show deriv G = g from funext fun s => (dG s).deriv]; exact hg⟩
    convert this using 1; norm_num
  obtain ⟨M, hM⟩ : ∃ M, ∀ s, |G s| ≤ M := by
    refine ⟨∫ t, ‖g t‖, fun s => ?_⟩
    refine (intervalIntegral.norm_integral_le_integral_norm_uIoc (f := g) (μ := volume)).trans ?_
    exact setIntegral_le_integral (hgcont.integrable_of_hasCompactSupport hgc).norm
      (Eventually.of_forall fun _ => norm_nonneg _)
  obtain ⟨M1, _, hM1⟩ := bdd g hgcont hgc
  obtain ⟨M2, _, hM2⟩ := bdd _ hg'c hgc.deriv
  obtain ⟨M3, _, hM3⟩ := bdd (fun s => bb B θ s * g s) (hbc.mul hgcont) hgc.mul_left
  obtain ⟨M4, h04, hM4⟩ := bdd χ χ.continuous hχc
  obtain ⟨M5, h05, hM5⟩ := bdd X1 cX1 hχc.deriv
  obtain ⟨M6, h06, hM6⟩ := bdd X2 cX2 hχc.deriv.deriv
  obtain ⟨M7, h07, hM7⟩ := bdd (fun s => s * X1 s) (continuous_id.mul cX1) hχc.deriv.mul_left
  let N : ℕ → ℝ := fun n => n + 1
  have hN : ∀ n, 1 ≤ N n := fun n => by simp [N]
  have hN0 : ∀ n, 0 < N n := fun n => lt_of_lt_of_le one_pos (hN n)
  have hNi : ∀ n, |(N n)⁻¹| ≤ 1 := fun n => by
    rw [abs_of_pos (inv_pos.2 (hN0 n))]; exact inv_le_one_of_one_le₀ (hN n)
  let v : ℕ → ℝ → ℝ := fun n s => χ (s * (N n)⁻¹)
  let v1 : ℕ → ℝ → ℝ := fun n s => X1 (s * (N n)⁻¹) * (N n)⁻¹
  let v2 : ℕ → ℝ → ℝ := fun n s => X2 (s * (N n)⁻¹) * (N n)⁻¹ * (N n)⁻¹
  have dm : ∀ n s, HasDerivAt (fun s => s * (N n)⁻¹) (N n)⁻¹ s := fun n s => by
    simpa using (hasDerivAt_id s).mul_const (N n)⁻¹
  have dv : ∀ n s, HasDerivAt (v n) (v1 n s) s := fun n s => (dX _).comp s (dm n s)
  have dv1 : ∀ n s, HasDerivAt (v1 n) (v2 n s) s := fun n s =>
    ((dX1 _).comp s (dm n s)).mul_const _
  let u : ℕ → ℝ → ℝ := fun n s => G s * v n s
  let u1 : ℕ → ℝ → ℝ := fun n s => g s * v n s + G s * v1 n s
  let u2 : ℕ → ℝ → ℝ := fun n s => (deriv g s * v n s + g s * v1 n s) + (g s * v1 n s + G s * v2 n s)
  have du : ∀ n s, HasDerivAt (u n) (u1 n s) s := fun n s => (dG s).mul (dv n s)
  have du1 : ∀ n s, HasDerivAt (u1 n) (u2 n s) s := fun n s =>
    ((hgd s).mul (dv n s)).add ((dG s).mul (dv1 n s))
  let F : ℕ → ℝ × ℝ → ℝ := fun n y =>
      (u2 n (y.1 + y.2) + bb B θ (y.1 + y.2) * u1 n (y.1 + y.2)) * v n ((1 - p) * y.1 - p * y.2)
      + u n (y.1 + y.2) * (p * (1 - p) * v2 n ((1 - p) * y.1 - p * y.2)
          - ((1 - p) * y.1 - p * y.2) * v1 n ((1 - p) * y.1 - p * y.2))
  have vbig : ∀ n s, 2 * N n ≤ |s| → v n s = 0 := by
    intro n s hs
    apply χ.zero_of_le_dist
    simp only [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.2 (hN0 n))]
    rw [← div_eq_mul_inv, le_div_iff₀ (hN0 n)]; exact hs
  have F0 : ∀ n, ∫ y, F n y ∂υ = 0 := by
    intro n
    have cv : ContDiff ℝ 2 (v n) := hχ2.comp (contDiff_id.mul contDiff_const)
    have cu : ContDiff ℝ 2 (u n) := GC.mul cv
    have := H (fun y => u n (y.1 + y.2) * v n ((1 - p) * y.1 - p * y.2))
      ((cu.comp (contDiff_fst.add contDiff_snd)).mul
        (cv.comp ((contDiff_const.mul contDiff_fst).sub (contDiff_const.mul contDiff_snd)))) (by
        apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) (4 * N n))
        intro y hy
        by_contra hne
        apply hy
        have h1 : |y.1 + y.2| < 2 * N n := by
          by_contra h; exact hne (by simp [u, vbig n _ (not_lt.1 h)])
        have h2 : |(1 - p) * y.1 - p * y.2| < 2 * N n := by
          by_contra h; exact hne (by simp [vbig n _ (not_lt.1 h)])
        rw [abs_lt] at h1 h2
        have n0 := hN0 n
        rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_le, abs_le]
        refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
        nlinarith [mul_pos hp0 (sub_pos.2 h1.1), mul_pos hp0 (sub_pos.2 h1.2),
          mul_pos (sub_pos.2 hp1) (sub_pos.2 h1.1), mul_pos (sub_pos.2 hp1) (sub_pos.2 h1.2),
          mul_pos hp0 n0, mul_pos (sub_pos.2 hp1) n0])
    rw [← this]
    congr 1; ext y
    exact (genprod B θ p _ _ _ _ _ _ (du n) (du1 n) (dv n) (dv1 n) y).symm
  have cGG : Continuous G := GC.continuous
  have cF : ∀ n, Continuous (F n) := by
    intro n
    have := χ.continuous
    simp only [F, u, u1, u2, v, v1, v2]
    fun_prop
  have bv : ∀ n s, |v n s| ≤ M4 := fun n s => hM4 _
  have bv1 : ∀ n s, |v1 n s| ≤ M5 := fun n s => by
    have := mulb (hM5 (s * (N n)⁻¹)) (hNi n); rwa [mul_one] at this
  have bv2 : ∀ n s, |v2 n s| ≤ M6 := fun n s => by
    have := mulb (mulb (hM6 (s * (N n)⁻¹)) (hNi n)) (hNi n); rwa [mul_one, mul_one] at this
  have bsv : ∀ n s, |s * v1 n s| ≤ M7 := fun n s => by
    have := hM7 (s * (N n)⁻¹)
    simp only [v1]; convert this using 2; ring
  have bbv : ∀ n s, |bb B θ s * v1 n s| ≤ |B| * M5 + M7 + |1 - θ| * M7 := by
    intro n s
    have e : bb B θ s * v1 n s = B * v1 n s + (-(s * v1 n s)) + (1 - θ) * (max s 0 * v1 n s) := by
      unfold bb; ring
    rw [e]
    refine addb (addb (mulb le_rfl (bv1 n s)) (by rw [abs_neg]; exact bsv n s)) (mulb le_rfl ?_)
    rcases le_total s 0 with h | h
    · simpa [max_eq_right h] using h07
    · rw [max_eq_left h]; exact bsv n s
  have bF : ∃ K, ∀ n y, ‖F n y‖ ≤ K := by
    refine ⟨(((M2 * M4 + M1 * M5) + (M1 * M5 + M * M6)) + (M3 * M4
      + M * (|B| * M5 + M7 + |1 - θ| * M7))) * M4 + M * M4 * (|p * (1 - p)| * M6 + M7), fun n y => ?_⟩
    · have e : F n y = ((((deriv g (y.1+y.2) * v n (y.1+y.2) + g (y.1+y.2) * v1 n (y.1+y.2))
          + (g (y.1+y.2) * v1 n (y.1+y.2) + G (y.1+y.2) * v2 n (y.1+y.2)))
          + ((bb B θ (y.1+y.2) * g (y.1+y.2)) * v n (y.1+y.2)
            + G (y.1+y.2) * (bb B θ (y.1+y.2) * v1 n (y.1+y.2))))) * v n ((1 - p) * y.1 - p * y.2)
          + (G (y.1+y.2) * v n (y.1+y.2)) * (p * (1 - p) * v2 n ((1 - p) * y.1 - p * y.2)
          + (-(((1 - p) * y.1 - p * y.2) * v1 n ((1 - p) * y.1 - p * y.2)))) := by
        simp only [F, u, u1, u2]; ring
      rw [e, Real.norm_eq_abs]
      exact addb (mulb (addb (addb (addb (mulb (hM2 _) (bv _ _)) (mulb (hM1 _) (bv1 _ _)))
        (addb (mulb (hM1 _) (bv1 _ _)) (mulb (hM _) (bv2 _ _))))
        (addb (mulb (hM3 _) (bv _ _)) (mulb (hM _) (bbv _ _)))) (bv _ _))
        (mulb (mulb (hM _) (bv _ _)) (addb (mulb le_rfl (bv2 _ _))
          (by rw [abs_neg]; exact bsv _ _)))
  obtain ⟨K, hK⟩ := bF
  have vsmall : ∀ s, ∀ᶠ n in atTop, v n s = 1 ∧ v1 n s = 0 ∧ v2 n s = 0 := by
    intro s
    obtain ⟨m, hm⟩ := exists_nat_gt |s|
    filter_upwards [eventually_ge_atTop m] with n hn
    have hs : s * (N n)⁻¹ ∈ Metric.ball (0:ℝ) χ.rIn := by
      simp only [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos (inv_pos.2 (hN0 n))]
      rw [← div_eq_mul_inv, div_lt_iff₀ (hN0 n)]
      have : (m:ℝ) ≤ n := by exact_mod_cast hn
      simp only [χ, N]; linarith
    have e1 := χ.eventuallyEq_one_of_mem_ball hs
    have e2 : X1 =ᶠ[𝓝 (s * (N n)⁻¹)] deriv (1 : ℝ → ℝ) := e1.deriv
    have e3 := e2.deriv_eq
    have z1 : deriv (1 : ℝ → ℝ) = 0 := by ext x; simp
    refine ⟨e1.eq_of_nhds, ?_, ?_⟩
    · simp only [v1, e2.eq_of_nhds, z1]; simp
    · have : X2 (s * (N n)⁻¹) = 0 := by rw [hX2, e3, z1]; simp
      simp only [v2, this]; simp
  have T := tendsto_integral_of_dominated_convergence (μ := υ) (F := F)
    (f := fun y => deriv g (y.1 + y.2) + bb B θ (y.1 + y.2) * g (y.1 + y.2)) (fun _ => K)
    (fun n => (cF n).aestronglyMeasurable) (integrable_const _)
    (fun n => Eventually.of_forall (hK n)) (Eventually.of_forall fun y => by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [vsmall (y.1 + y.2), vsmall ((1 - p) * y.1 - p * y.2)] with n h1 h2
      simp only [F, u, u1, u2, h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]; ring)
  simp only [F0] at T
  exact tendsto_nhds_unique T tendsto_const_nhds |>.symm ▸ rfl


theorem prob (w : ℝ → ℝ) (hi : Integrable (fun s => Real.exp (w s))) :
    ∃ c : ℝ, 0 < c ∧ IsProbabilityMeasure
      (volume.withDensity fun s => ENNReal.ofReal (c * Real.exp (w s))) := by
  have h0 : 0 < ∫ s, Real.exp (w s) := integral_exp_pos hi
  refine ⟨(∫ s, Real.exp (w s))⁻¹, inv_pos.2 h0, ⟨?_⟩⟩
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _)
      (Eventually.of_forall fun s => by positivity), integral_const_mul,
    inv_mul_cancel₀ h0.ne', ENNReal.ofReal_one]

theorem ibp (w a ψ ψ1 : ℝ → ℝ) (c : ℝ) (hc : 0 ≤ c) (hw : ∀ s, HasDerivAt w (a s) s)
    (ha : Continuous a) (hψ : ∀ s, HasDerivAt ψ (ψ1 s) s) (h1 : Continuous ψ1)
    (hs : HasCompactSupport ψ) (hs1 : HasCompactSupport ψ1) :
    ∫ s, (ψ1 s + a s * ψ s) ∂(volume.withDensity fun s => ENNReal.ofReal (c * Real.exp (w s))) = 0 := by
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun s => (hw s).continuousAt
  have hψc : Continuous ψ := continuous_iff_continuousAt.2 fun s => (hψ s).continuousAt
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop) (by simp)]
  simp only [smul_eq_mul]
  have e1 : ∀ s, (ENNReal.ofReal (c * Real.exp (w s))).toReal = c * Real.exp (w s) :=
    fun s => ENNReal.toReal_ofReal (by positivity)
  simp only [e1]
  apply integral_eq_zero_of_hasDerivAt_of_integrable (f := fun s => c * Real.exp (w s) * ψ s)
  · intro s
    exact ((((hw s).exp).const_mul c).mul (hψ s)).congr_deriv (by ring)
  · exact Continuous.integrable_of_hasCompactSupport (by fun_prop)
      ((hs1.add (hs.mul_left (f := a))).mul_left (f := fun s => c * Real.exp (w s)))
  · exact Continuous.integrable_of_hasCompactSupport (by fun_prop) hs.mul_left

noncomputable def Q (v : ℝ × ℝ) (f : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ := fderiv ℝ f y v

theorem Q_line (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) (γ1 γ2 : ℝ → ℝ) (a b t : ℝ)
    (h1 : HasDerivAt γ1 a t) (h2 : HasDerivAt γ2 b t) :
    HasDerivAt (fun t => f (γ1 t, γ2 t))
      (a * Q (1, 0) f (γ1 t, γ2 t) + b * Q (0, 1) f (γ1 t, γ2 t)) t := by
  have := ((hf.differentiable one_ne_zero (γ1 t, γ2 t)).hasFDerivAt).comp_hasDerivAt t
    (h1.prodMk h2)
  refine this.congr_deriv ?_
  unfold Q
  rw [show ((a, b) : ℝ × ℝ) = a • (1, 0) + b • (0, 1) by simp, map_add, map_smul, map_smul]
  simp

theorem pOne (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) : partialOne f = Q (1, 0) f := by
  funext y
  have := (Q_line f hf (fun t => t) (fun _ => y.2) 1 0 y.1 (hasDerivAt_id _) (hasDerivAt_const _ _)).deriv
  unfold partialOne; rw [this]; simp
theorem pTwo (f : ℝ × ℝ → ℝ) (hf : ContDiff ℝ 1 f) : partialTwo f = Q (0, 1) f := by
  funext y
  have := (Q_line f hf (fun _ => y.1) (fun t => t) 0 1 y.2 (hasDerivAt_const _ _) (hasDerivAt_id _)).deriv
  unfold partialTwo; rw [this]; simp

theorem slice (f : ℝ × ℝ → ℝ) (hc : HasCompactSupport f) (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    HasCompactSupport (fun z : ℝ × ℝ => f (p * z.1 + z.2, (1 - p) * z.1 - z.2)) ∧
    (∀ d, HasCompactSupport (fun s : ℝ => f (p * s + d, (1 - p) * s - d))) ∧
    (∀ s, HasCompactSupport (fun d : ℝ => f (p * s + d, (1 - p) * s - d))) := by
  obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall (0 : ℝ × ℝ)
  have hz : ∀ s d, 2 * R < |s| ∨ 2 * R < |d| → f (p * s + d, (1 - p) * s - d) = 0 := by
    intro s d ht
    by_contra hne
    have := hR (subset_tsupport _ (Function.mem_support.2 hne))
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_le, abs_le] at this
    dsimp only at this
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := this
    have hs : |s| ≤ 2 * R := by rw [abs_le]; constructor <;> linarith
    have hd : |d| ≤ 2 * R := by
      rw [abs_le]
      constructor <;> nlinarith
    rcases ht with h | h <;> linarith
  refine ⟨?_, fun d => ?_, fun s => ?_⟩
  · apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ × ℝ) (2 * R))
    intro z hz'
    apply hz
    by_contra h
    push Not at h
    apply hz'
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    exact h
  · apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (2 * R))
    intro z hz'
    exact hz _ _ (Or.inl (by simpa using hz'))
  · apply HasCompactSupport.intro (isCompact_closedBall (0 : ℝ) (2 * R))
    intro z hz'
    exact hz _ _ (Or.inr (by simpa using hz'))

theorem BB_int (B θ : ℝ) (hθ : 0 < θ) : Integrable (fun s => Real.exp (BB B θ s)) := by
  set m := min 1 θ / 4 with hm
  have hm0 : 0 < m := by positivity
  have h1 := (integrable_exp_neg_mul_sq hm0).const_mul (Real.exp (B ^ 2 / (4 * m)))
  have hcB := BB_cont B θ
  refine h1.mono' (by fun_prop) (Eventually.of_forall fun s => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  apply Real.exp_le_exp.2
  have a1 : m ≤ 1 / 4 := by rw [hm]; linarith [min_le_left 1 θ]
  have a2 : m ≤ θ / 4 := by rw [hm]; linarith [min_le_right 1 θ]
  have a3 : B * s ≤ B ^ 2 / (4 * m) + m * s ^ 2 := by
    have : B ^ 2 / (4 * m) + m * s ^ 2 - B * s = (B - 2 * m * s) ^ 2 / (4 * m) := by
      field_simp; ring
    have : 0 ≤ (B - 2 * m * s) ^ 2 / (4 * m) := by positivity
    linarith
  unfold BB
  rcases le_total s 0 with h | h
  · rw [max_eq_right h]; nlinarith [sq_nonneg s]
  · rw [max_eq_left h]; nlinarith [sq_nonneg s]

theorem prodz (ν1 ν2 : Measure ℝ) [IsProbabilityMeasure ν1] [IsProbabilityMeasure ν2] (q : ℝ)
    (f g : ℝ × ℝ → ℝ) (hf : Integrable f (ν1.prod ν2)) (hg : Integrable g (ν1.prod ν2))
    (h1 : ∀ d, ∫ s, f (s, d) ∂ν1 = 0) (h2 : ∀ s, ∫ d, g (s, d) ∂ν2 = 0) :
    ∫ z, (f z + q * g z) ∂(ν1.prod ν2) = 0 := by
  rw [integral_add hf (hg.const_mul q), integral_const_mul, integral_prod_symm _ hf,
    integral_prod _ hg]
  simp only [h1, h2]; simp

theorem integ (ν : Measure (ℝ × ℝ)) [IsProbabilityMeasure ν] (u u1 a : ℝ × ℝ → ℝ)
    (cu : Continuous u) (cu1 : Continuous u1) (ca : Continuous a) (su : HasCompactSupport u)
    (su1 : HasCompactSupport u1) : Integrable (fun z => u1 z + a z * u z) ν :=
  Continuous.integrable_of_hasCompactSupport (cu1.add (ca.mul cu)) (su1.add su.mul_left)

theorem prodzero (p k q c1 c2 : ℝ) (hp0 : 0 < p) (hp1 : p < 1) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2)
    (w a : ℝ → ℝ) (hw : ∀ s, HasDerivAt w (a s) s) (ha : Continuous a)
    (ν1 ν2 : Measure ℝ) [IsProbabilityMeasure ν1] [IsProbabilityMeasure ν2]
    (hν1 : ν1 = volume.withDensity fun s => ENNReal.ofReal (c1 * Real.exp (w s)))
    (hν2 : ν2 = volume.withDensity fun d : ℝ => ENNReal.ofReal (c2 * Real.exp (k * d ^ 2)))
    (U U1 V V1 : ℝ × ℝ → ℝ) (cU : Continuous U) (cU1 : Continuous U1) (cV : Continuous V)
    (cV1 : Continuous V1) (sU : HasCompactSupport U) (sU1 : HasCompactSupport U1)
    (sV : HasCompactSupport V) (sV1 : HasCompactSupport V1)
    (dU : ∀ s d : ℝ, HasDerivAt (fun s => U (p * s + d, (1 - p) * s - d)) (U1 (p * s + d, (1 - p) * s - d)) s)
    (dV : ∀ s d : ℝ, HasDerivAt (fun d => V (p * s + d, (1 - p) * s - d)) (V1 (p * s + d, (1 - p) * s - d)) d) :
    ∫ z : ℝ × ℝ, ((U1 (p * z.1 + z.2, (1 - p) * z.1 - z.2) + a z.1 * U (p * z.1 + z.2, (1 - p) * z.1 - z.2))
        + q * (V1 (p * z.1 + z.2, (1 - p) * z.1 - z.2)
          + (k * (2 * z.2)) * V (p * z.1 + z.2, (1 - p) * z.1 - z.2))) ∂(ν1.prod ν2) = 0 := by
  have hT : Continuous (fun z : ℝ × ℝ => (p * z.1 + z.2, (1 - p) * z.1 - z.2)) := by fun_prop
  refine prodz ν1 ν2 q _ _
    (integ _ _ _ (fun z => a z.1) (cU.comp hT) (cU1.comp hT) (ha.comp continuous_fst)
      (slice U sU p hp0 hp1).1 (slice U1 sU1 p hp0 hp1).1)
    (integ _ _ _ (fun z => k * (2 * z.2)) (cV.comp hT) (cV1.comp hT) (by fun_prop)
      (slice V sV p hp0 hp1).1 (slice V1 sV1 p hp0 hp1).1) ?_ ?_
  · intro d
    rw [hν1]
    exact ibp w a (fun s => U (p * s + d, (1 - p) * s - d)) (fun s => U1 (p * s + d, (1 - p) * s - d))
      c1 hc1 hw ha (fun s => dU s d) (cU1.comp (by fun_prop)) ((slice U sU p hp0 hp1).2.1 d)
      ((slice U1 sU1 p hp0 hp1).2.1 d)
  · intro s
    rw [hν2]
    exact ibp (fun d => k * d ^ 2) (fun d => k * (2 * d)) (fun d => V (p * s + d, (1 - p) * s - d))
      (fun d => V1 (p * s + d, (1 - p) * s - d)) c2 hc2
      (fun d => by simpa using ((hasDerivAt_id d).pow 2).const_mul k) (by fun_prop)
      (fun d => dV s d) (cV1.comp (by fun_prop)) ((slice V sV p hp0 hp1).2.2 s)
      ((slice V1 sV1 p hp0 hp1).2.2 s)

theorem exists_inv (B θ p : ℝ) (hθ : 0 < θ) (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ υ : Measure (ℝ × ℝ), IsProbabilityMeasure υ ∧ IsInvariant B θ p 1 1 υ := by
  have hq : 0 < p * (1 - p) := mul_pos hp0 (by linarith)
  set q := p * (1 - p) with hqd
  obtain ⟨c1, hc1, P1⟩ := prob (BB B θ) (BB_int B θ hθ)
  have hgi : Integrable (fun d : ℝ => Real.exp (-(1 / (2 * q)) * d ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  obtain ⟨c2, hc2, P2⟩ := prob (fun d => -(1 / (2 * q)) * d ^ 2) hgi
  set ν1 := volume.withDensity fun s => ENNReal.ofReal (c1 * Real.exp (BB B θ s)) with hν1
  set ν2 := volume.withDensity fun d : ℝ => ENNReal.ofReal (c2 * Real.exp (-(1 / (2 * q)) * d ^ 2)) with hν2
  have hT : Continuous (fun z : ℝ × ℝ => (p * z.1 + z.2, (1 - p) * z.1 - z.2)) := by fun_prop
  refine ⟨(ν1.prod ν2).map (fun z => (p * z.1 + z.2, (1 - p) * z.1 - z.2)),
    Measure.isProbabilityMeasure_map hT.aemeasurable, ?_⟩
  intro f hf hc
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have cQ : ∀ v, ContDiff ℝ 1 (Q v f) := fun v => by
    unfold Q
    exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have cQQ : ∀ v w, Continuous (Q w (Q v f)) := fun v w => by
    have := ((cQ v).continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := w))
    exact this
  have sQ : ∀ v, HasCompactSupport (Q v f) := fun v => hc.fderiv_apply (𝕜 := ℝ) v
  have sQQ : ∀ v w, HasCompactSupport (Q w (Q v f)) := fun v w => (sQ v).fderiv_apply (𝕜 := ℝ) w
  have cQ0 : ∀ v, Continuous (Q v f) := fun v => (cQ v).continuous
  have hbc := bb_cont B θ
  let e1 : ℝ × ℝ := (1, 0)
  let e2 : ℝ × ℝ := (0, 1)
  let T : ℝ × ℝ → ℝ × ℝ := fun z => (p * z.1 + z.2, (1 - p) * z.1 - z.2)
  let U1 : ℝ × ℝ → ℝ := fun y => p * (p * Q e1 (Q e1 f) y + (1 - p) * Q e2 (Q e1 f) y)
      + (1 - p) * (p * Q e1 (Q e2 f) y + (1 - p) * Q e2 (Q e2 f) y)
  let U : ℝ × ℝ → ℝ := fun y => p * Q e1 f y + (1 - p) * Q e2 f y
  let V1 : ℝ × ℝ → ℝ := fun y => (1 * Q e1 (Q e1 f) y + (-1) * Q e2 (Q e1 f) y)
      - (1 * Q e1 (Q e2 f) y + (-1) * Q e2 (Q e2 f) y)
  let V : ℝ × ℝ → ℝ := fun y => Q e1 f y - Q e2 f y
  have cU1 : Continuous U1 := by
    have := cQQ e1 e1; have := cQQ e1 e2; have := cQQ e2 e1; have := cQQ e2 e2
    simp only [U1]; fun_prop
  have cV1 : Continuous V1 := by
    have := cQQ e1 e1; have := cQQ e1 e2; have := cQQ e2 e1; have := cQQ e2 e2
    simp only [V1]; fun_prop
  have cU : Continuous U := by have := cQ0 e1; have := cQ0 e2; simp only [U]; fun_prop
  have cV : Continuous V := by have := cQ0 e1; have := cQ0 e2; simp only [V]; fun_prop
  have sU1 : HasCompactSupport U1 :=
    ((((sQQ e1 e1).mul_left (f := fun _ => p)).add ((sQQ e1 e2).mul_left (f := fun _ => 1 - p))).mul_left
      (f := fun _ => p)).add
    ((((sQQ e2 e1).mul_left (f := fun _ => p)).add ((sQQ e2 e2).mul_left (f := fun _ => 1 - p))).mul_left
      (f := fun _ => 1 - p))
  have sV1 : HasCompactSupport V1 :=
    (((sQQ e1 e1).mul_left (f := fun _ => 1)).add ((sQQ e1 e2).mul_left (f := fun _ => -1))).sub
    (((sQQ e2 e1).mul_left (f := fun _ => 1)).add ((sQQ e2 e2).mul_left (f := fun _ => -1)))
  have sU : HasCompactSupport U :=
    ((sQ e1).mul_left (f := fun _ => p)).add ((sQ e2).mul_left (f := fun _ => 1 - p))
  have sV : HasCompactSupport V := (sQ e1).sub (sQ e2)
  have hgen : ∀ z : ℝ × ℝ, generator B θ p 1 1 f (T z) =
      (U1 (T z) + bb B θ z.1 * U (T z)) + q * (V1 (T z) + (-(1 / (2 * q)) * (2 * z.2)) * V (T z)) := by
    intro z
    have hS : (T z).1 + (T z).2 = z.1 := by simp only [T]; ring
    unfold generator driftOne driftTwo
    rw [hS, pOne f hf1, pTwo f hf1, pOne _ (cQ _), pTwo _ (cQ _)]
    have h3 : q * (V1 (T z) + (-(1 / (2 * q)) * (2 * z.2)) * V (T z)) = q * V1 (T z) - z.2 * V (T z) := by
      field_simp; ring
    rw [h3]
    simp only [U1, U, V1, V, e1, e2, bb, hqd]
    have t1 : (T z).1 = p * z.1 + z.2 := rfl
    have t2 : (T z).2 = (1 - p) * z.1 - z.2 := rfl
    rw [t1, t2]
    ring
  rw [integral_map hT.aemeasurable (by
    have : generator B θ p 1 1 f = fun y => p * Q e1 (Q e1 f) y + (1 - p) * Q e2 (Q e2 f) y
        + driftOne B θ p 1 y * Q e1 f y + driftTwo B θ p 1 y * Q e2 f y := by
      funext y; unfold generator
      rw [pOne f hf1, pTwo f hf1, pOne _ (cQ _), pTwo _ (cQ _)]
    rw [this]
    have := cQQ e1 e1; have := cQQ e2 e2; have := cQ0 e1; have := cQ0 e2
    unfold driftOne driftTwo
    exact Continuous.aestronglyMeasurable (by fun_prop))]
  have hcongr : ∫ z, generator B θ p 1 1 f (p * z.1 + z.2, (1 - p) * z.1 - z.2) ∂(ν1.prod ν2)
      = ∫ z, ((U1 (T z) + bb B θ z.1 * U (T z))
        + q * (V1 (T z) + (-(1 / (2 * q)) * (2 * z.2)) * V (T z))) ∂(ν1.prod ν2) :=
    integral_congr_ae (Eventually.of_forall hgen)
  rw [hcongr]
  refine prodzero p (-(1 / (2 * q))) q c1 c2 hp0 hp1 hc1.le hc2.le (BB B θ) (bb B θ) (BB_deriv B θ) hbc
    ν1 ν2 hν1 hν2 U U1 V V1 cU cU1 cV cV1 sU sU1 sV sV1 ?_ ?_
  · intro s d
    have g1 : HasDerivAt (fun s => p * s + d) p s := by
      simpa using ((hasDerivAt_id s).const_mul p).add_const d
    have g2 : HasDerivAt (fun s => (1 - p) * s - d) (1 - p) s := by
      simpa using ((hasDerivAt_id s).const_mul (1 - p)).sub_const d
    exact ((Q_line _ (cQ e1) _ _ _ _ s g1 g2).const_mul p).add
      ((Q_line _ (cQ e2) _ _ _ _ s g1 g2).const_mul (1 - p))
  · intro s d
    have g1 : HasDerivAt (fun d => p * s + d) 1 d := (hasDerivAt_id d).const_add _
    have g2 : HasDerivAt (fun d => (1 - p) * s - d) (-1) d := (hasDerivAt_id d).const_sub _
    exact (Q_line _ (cQ e1) _ _ _ _ d g1 g2).sub (Q_line _ (cQ e2) _ _ _ _ d g1 g2)

theorem main :
    ∀ (B θ p μ₁ μ₂ : ℝ), 0 < θ → 0 < p → p < 1 → 0 < μ₁ → 0 < μ₂ →
      p / μ₁ + (1 - p) / μ₂ = 1 → μ₁ = μ₂ →
      (∃ υ : Measure (ℝ × ℝ), IsProbabilityMeasure υ ∧ IsInvariant B θ p μ₁ μ₂ υ) ∧
      ∀ υ : Measure (ℝ × ℝ), IsProbabilityMeasure υ → IsInvariant B θ p μ₁ μ₂ υ →
        Tendsto (fun x : ℝ =>
          Real.log (υ {y : ℝ × ℝ | x < max (y.1 + y.2) 0}).toReal / x ^ 2) atTop (𝓝 (-θ / 2)) := by
  intro B θ p μ₁ μ₂ hθ hp0 hp1 h1 h2 hm he
  subst he
  have : μ₁ = 1 := by field_simp at hm; linarith
  subst this
  refine ⟨exists_inv B θ p hθ hp0 hp1, fun υ hυ H => ?_⟩
  have hS : Measurable (fun y : ℝ × ℝ => y.1 + y.2) := by fun_prop
  have : IsProbabilityMeasure (υ.map fun y : ℝ × ℝ => y.1 + y.2) :=
    Measure.isProbabilityMeasure_map hS.aemeasurable
  have hbc := bb_cont B θ
  obtain ⟨c, hc, hν⟩ := dens B θ (υ.map fun y : ℝ × ℝ => y.1 + y.2) (by
    intro g hg hgc
    have a1 := hg.continuous
    have a2 := hg.continuous_deriv le_rfl
    rw [integral_map hS.aemeasurable (Continuous.aestronglyMeasurable (by fun_prop))]
    exact reduce B θ p hp0 hp1 υ H g hg hgc)
  refine (tail B θ hθ _ c hc hν).congr' ?_
  filter_upwards [Ioi_mem_atTop (0:ℝ)] with x hx
  rw [Measure.map_apply hS measurableSet_Ioi]
  congr 4
  ext y
  simp [not_lt.2 (le_of_lt (mem_Ioi.1 hx))]

end WF

theorem OMA.solution : type_of% @OMA.S_arxiv_1803_01082_c2.main := WF.main
