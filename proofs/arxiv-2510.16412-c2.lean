import OMAStatements.S_arxiv_2510_16412_c2
import Mathlib

/-!
Proof of arxiv-2510.16412-c2: the conjecture of Guedj and Zeriahi, kappa(mu, chi) < 1 whenever E_chi is contained in
L_chi(mu) (https://arxiv.org/abs/2510.16412), fails on the unit disc. The argument is our own.

Weight h(t) = e^t - 1. Measure mu = 2 L / (1 + L^2)^2 / |z|^2 dA with L = log (1/|z|); it is -Laplacian of arctan L.

1. Inclusion. Let u be a test function with int (e^(-u/M) - 1) dd^c u at most 1, and v = -u. Mollify v; superharmonicity
and positivity give v_eps(z) at most 16 v(w) when |z - w| < eps. For the convex function q(y) = (e^(y/l) - 1)_+^3 with
l = 48 M, integration by parts against the bounded superharmonic P = arctan L (regularized) gives
int q(v) (-Laplacian P) at most 2 pi sup P int q'(16 v) dd^c u, which is bounded by a constant depending on M only. So
int (e^(v/l) - 1) dmu is bounded uniformly, and Fatou passes to decreasing limits.

2. kappa = 1. For psi = (1/2) log ((|z|^2 + r) / (1 + r)) and R = (1/2) log ((1 + r) / r), r small, the integral of
h(s |psi|) dmu tends to 0 when s = a log (1 + R) / R with a < 2 (dominated by (1 + L)^a) and to infinity when a > 2
(mass of the disc |z|^2 < r, of order 1/R^2). So the quotient of the norms for mu/2 and mu is at least (2 - e)/(2 + e).
-/

namespace HE
section
open MeasureTheory Filter Topology Laplacian Metric
open scoped ENNReal Convolution

/-- directional derivative -/
noncomputable def D (a : ℂ) (f : ℂ → ℝ) : ℂ → ℝ := fun z => fderiv ℝ f z a

theorem D_contDiff {n : ℕ} {f : ℂ → ℝ} (hf : ContDiff ℝ (n+1 : ℕ) f) (a : ℂ) : ContDiff ℝ n (D a f) := by
  have : ContDiff ℝ n (fderiv ℝ f) := hf.fderiv_right (by norm_cast)
  exact this.clm_apply contDiff_const

theorem D_cs {f : ℂ → ℝ} (hf : HasCompactSupport f) (a : ℂ) : HasCompactSupport (D a f) :=
  hf.fderiv_apply ℝ a

theorem lap_eq {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (z : ℂ) :
    (Δ f) z = D 1 (D 1 f) z + D Complex.I (D Complex.I f) z := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ f) := hf.fderiv_right (by norm_num)
  have h2 : ∀ a, D a (D a f) z = fderiv ℝ (fderiv ℝ f) z a a := by
    intro a
    have := fderiv_clm_apply (𝕜 := ℝ) (c := fderiv ℝ f) (u := fun _ : ℂ => a) (x := z)
      (h1.differentiable (by norm_num) z) (differentiableAt_const a)
    unfold D
    rw [this]
    simp
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane, h2, h2]
  simp [iteratedFDeriv_two_apply]

theorem lap_cont {f : ℂ → ℝ} (hf : ContDiff ℝ 2 f) : Continuous (Δ f) := by
  have : Δ f = fun z => D 1 (D 1 f) z + D Complex.I (D Complex.I f) z := funext (lap_eq hf)
  rw [this]
  have h := fun a => (D_contDiff (n := 0) (D_contDiff (n := 1) hf a) a).continuous
  exact (h 1).add (h Complex.I)

theorem ibp1 {f g : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport f ∨ HasCompactSupport g) (a : ℂ) :
    ∫ z, f z * D a g z = - ∫ z, D a f z * g z := by
  have cf := (D_contDiff (n := 0) hf a).continuous
  have cg := (D_contDiff (n := 0) hg a).continuous
  refine integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable ?_ ?_ ?_
    (fun x _ => hf.differentiable (by norm_num) x) (fun x _ => hg.differentiable (by norm_num) x)
  · refine (cf.mul hg.continuous).integrable_of_hasCompactSupport ?_
    rcases hc with h | h
    · exact (D_cs h a).mul_right
    · exact h.mul_left
  · refine (hf.continuous.mul cg).integrable_of_hasCompactSupport ?_
    rcases hc with h | h
    · exact h.mul_right
    · exact (D_cs h a).mul_left
  · refine (hf.continuous.mul hg.continuous).integrable_of_hasCompactSupport ?_
    rcases hc with h | h
    · exact h.mul_right
    · exact h.mul_left

theorem ibp {f g : ℂ → ℝ} (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hc : HasCompactSupport f) : ∫ z, f z * (Δ g) z = ∫ z, (Δ f) z * g z := by
  have f1 := fun a => D_contDiff (n := 1) hf a
  have g1 := fun a => D_contDiff (n := 1) hg a
  have f2 := fun a => (D_contDiff (n := 0) (f1 a) a).continuous
  have g2 := fun a => (D_contDiff (n := 0) (g1 a) a).continuous
  have key : ∀ a, ∫ z, f z * D a (D a g) z = ∫ z, D a (D a f) z * g z := by
    intro a
    rw [ibp1 (hf.of_le (by norm_num)) (g1 a) (Or.inl hc),
      ibp1 (f1 a) (hg.of_le (by norm_num)) (Or.inl (D_cs hc a)), neg_neg]
  have e1 : ∀ z, f z * (Δ g) z = f z * D 1 (D 1 g) z + f z * D Complex.I (D Complex.I g) z := by
    intro z; rw [lap_eq hg]; ring
  have e2 : ∀ z, (Δ f) z * g z = D 1 (D 1 f) z * g z + D Complex.I (D Complex.I f) z * g z := by
    intro z; rw [lap_eq hf]; ring
  simp_rw [e1, e2]
  rw [integral_add, integral_add, key, key]
  · exact ((f2 _).mul hg.continuous).integrable_of_hasCompactSupport (D_cs (D_cs hc _) _).mul_right
  · exact ((f2 _).mul hg.continuous).integrable_of_hasCompactSupport (D_cs (D_cs hc _) _).mul_right
  · exact (hf.continuous.mul (g2 _)).integrable_of_hasCompactSupport hc.mul_right
  · exact (hf.continuous.mul (g2 _)).integrable_of_hasCompactSupport hc.mul_right

theorem c2_of {q q1 q2 : ℝ → ℝ} (h1 : ∀ x, HasDerivAt q (q1 x) x) (h2 : ∀ x, HasDerivAt q1 (q2 x) x)
    (h3 : Continuous q2) : ContDiff ℝ 2 q := by
  have e1 : deriv q = q1 := funext fun x => (h1 x).deriv
  have e2 : deriv q1 = q2 := funext fun x => (h2 x).deriv
  have c1 : ContDiff ℝ 1 q1 :=
    contDiff_one_iff_deriv.2 ⟨fun x => (h2 x).differentiableAt, e2 ▸ h3⟩
  have : ContDiff ℝ (1 + 1) q := contDiff_succ_iff_deriv.2
    ⟨fun x => (h1 x).differentiableAt, by simp, e1 ▸ c1⟩
  exact this.of_le (by norm_num)

theorem D_comp {q q1 : ℝ → ℝ} (h1 : ∀ x, HasDerivAt q (q1 x) x) {w : ℂ → ℝ} (hw : ContDiff ℝ 1 w)
    (a z : ℂ) : D a (fun z => q (w z)) z = q1 (w z) * D a w z := by
  unfold D
  have := (h1 (w z)).comp_hasFDerivAt z (hw.differentiable (by norm_num) z).hasFDerivAt
  have h2 : fderiv ℝ (fun z => q (w z)) z = q1 (w z) • fderiv ℝ w z := this.fderiv
  rw [h2]; simp

theorem D_mul {f g : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (hg : ContDiff ℝ 1 g)
    (a z : ℂ) : D a (fun z => f z * g z) z = f z * D a g z + D a f z * g z := by
  unfold D
  have := (hf.differentiable (by norm_num) z).hasFDerivAt.mul (hg.differentiable (by norm_num) z).hasFDerivAt
  have h2 : fderiv ℝ (fun z => f z * g z) z = f z • fderiv ℝ g z + g z • fderiv ℝ f z := this.fderiv
  rw [h2]; simp; ring

theorem chain {q q1 q2 : ℝ → ℝ} (h1 : ∀ x, HasDerivAt q (q1 x) x) (h2 : ∀ x, HasDerivAt q1 (q2 x) x)
    (h3 : Continuous q2) {w : ℂ → ℝ} (hw : ContDiff ℝ 2 w) (z : ℂ) :
    (Δ (fun z => q (w z))) z = q2 (w z) * (D 1 w z ^ 2 + D Complex.I w z ^ 2) + q1 (w z) * (Δ w) z := by
  have hq := c2_of h1 h2 h3
  have hq1 : ContDiff ℝ 1 q1 := by
    have e2 : deriv q1 = q2 := funext fun x => (h2 x).deriv
    exact contDiff_one_iff_deriv.2 ⟨fun x => (h2 x).differentiableAt, e2 ▸ h3⟩
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have key : ∀ a, D a (D a (fun z => q (w z))) z = q2 (w z) * D a w z ^ 2 + q1 (w z) * D a (D a w) z := by
    intro a
    have : D a (fun z => q (w z)) = fun z => q1 (w z) * D a w z := funext fun z => D_comp h1 hw1 a z
    have hq1w : ContDiff ℝ 1 (fun z => q1 (w z)) := hq1.comp hw1
    rw [this, D_mul hq1w (D_contDiff (n := 1) hw a), D_comp h2 hw1]
    ring
  have hqw : ContDiff ℝ 2 (fun z => q (w z)) := hq.comp hw
  rw [lap_eq hqw, key, key, lap_eq hw]; ring

theorem D_conv {v η : ℂ → ℝ} (hv : LocallyIntegrable v) (hη : ContDiff ℝ 1 η) (hc : HasCompactSupport η)
    (a : ℂ) : D a (v ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] η) =
      (v ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (D a η)) := by
  funext z
  have := hc.hasFDerivAt_convolution_right (ContinuousLinearMap.mul ℝ ℝ) hv hη z
  unfold D
  rw [this.fderiv, convolution_precompR_apply _ hv (hc.fderiv ℝ) (hη.continuous_fderiv (by norm_num))]

theorem lap_conv {v η : ℂ → ℝ} (hv : LocallyIntegrable v) (hη : ContDiff ℝ 2 η) (hc : HasCompactSupport η)
    (z : ℂ) : (Δ (v ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] η)) z = ∫ t, v t * (Δ η) (z - t) := by
  have h1 : ContDiff ℝ 2 (v ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] η) := by
    exact_mod_cast hc.contDiff_convolution_right (n := 2) (ContinuousLinearMap.mul ℝ ℝ) hv (by exact_mod_cast hη)
  have d1 := fun a => D_contDiff (n := 1) hη a
  have d2 := fun a => (D_contDiff (n := 0) (d1 a) a).continuous
  rw [lap_eq h1, D_conv hv (hη.of_le (by norm_num)) hc, D_conv hv (hη.of_le (by norm_num)) hc,
    D_conv hv (d1 _) (D_cs hc _), D_conv hv (d1 _) (D_cs hc _)]
  unfold convolution
  rw [← integral_add]
  · congr 1; funext t; rw [lap_eq hη]; simp; ring
  · exact (D_cs (D_cs hc 1) 1).convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hv (d2 1) z
  · exact (D_cs (D_cs hc _) _).convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) hv (d2 _) z

theorem D_refl {η : ℂ → ℝ} (hη : ContDiff ℝ 1 η) (z a t : ℂ) :
    D a (fun t => η (z - t)) t = - D a η (z - t) := by
  unfold D
  have h := (hη.differentiable (by norm_num) (z - t)).hasFDerivAt.comp t
    ((hasFDerivAt_const z t).sub (hasFDerivAt_id t))
  have : fderiv ℝ (fun t => η (z - t)) t = (fderiv ℝ η (z - t)).comp (0 - ContinuousLinearMap.id ℝ ℂ) :=
    h.fderiv
  rw [this]; simp

theorem lap_refl {η : ℂ → ℝ} (hη : ContDiff ℝ 2 η) (z t : ℂ) :
    (Δ (fun t => η (z - t))) t = (Δ η) (z - t) := by
  have h1 : ContDiff ℝ 2 (fun t => η (z - t)) := hη.comp (contDiff_const.sub contDiff_id)
  have key : ∀ a, D a (D a (fun t => η (z - t))) t = D a (D a η) (z - t) := by
    intro a
    have e : D a (fun t => η (z - t)) = fun t => (-1 : ℝ) * D a η (z - t) := by
      funext s; rw [D_refl (hη.of_le (by norm_num))]; ring
    have h2 : ContDiff ℝ 1 (fun t => D a η (z - t)) :=
      (D_contDiff (n := 1) hη a).comp (contDiff_const.sub contDiff_id)
    rw [e, D_mul contDiff_const h2, D_refl (D_contDiff (n := 1) hη a)]
    simp [D]
  rw [lap_eq h1, lap_eq hη, key, key]

end
end HE

namespace HE
section
open MeasureTheory Filter Topology Laplacian Metric
open scoped ENNReal Convolution

noncomputable def dens (z : ℂ) : ℝ := 2 * (-Real.log ‖z‖) / (1 + Real.log ‖z‖ ^ 2) ^ 2 / ‖z‖ ^ 2

theorem dens_nonneg {z : ℂ} (hz : z ∈ ball (0:ℂ) 1) : 0 ≤ dens z := by
  have h : ‖z‖ < 1 := by simpa using hz
  have := Real.log_nonpos (norm_nonneg z) h.le
  unfold dens
  have : 0 ≤ -Real.log ‖z‖ := by linarith
  positivity

theorem dens_meas : Measurable dens := by
  unfold dens; fun_prop

theorem rad_int {b : ℝ} (hb : b < 0) :
    IntegrableOn (fun r : ℝ => (1 - Real.log r) ^ (b - 1) / r) (Set.Ioo 0 1) := by
  set W : ℝ → ℝ := fun r => if r ≤ 0 then 0 else (1 - Real.log r) ^ b with hW
  have h1 : IntegrableOn (fun r : ℝ => (-b) * ((1 - Real.log r) ^ (b - 1) / r)) (Set.Ioc 0 1) := by
    refine intervalIntegral.integrableOn_deriv_of_nonneg (g := W) ?_ ?_ ?_
    · intro x hx
      rcases eq_or_lt_of_le hx.1 with h0 | h0
      · subst h0
        have hz : W 0 = 0 := by simp [hW]
        unfold ContinuousWithinAt
        rw [hz]
        have t1 : Tendsto (fun r : ℝ => 1 - Real.log r) (𝓝[>] 0) atTop := by
          have := Real.tendsto_log_nhdsGT_zero
          exact tendsto_atTop_add_const_left _ _ (tendsto_neg_atBot_atTop.comp this)
        have t2 : Tendsto (fun r : ℝ => (1 - Real.log r) ^ b) (𝓝[>] 0) (𝓝 0) := by
          have := (tendsto_rpow_neg_atTop (y := -b) (by linarith)).comp t1
          simpa [Function.comp_def] using this
        have t3 : Tendsto W (𝓝[>] 0) (𝓝 0) := by
          refine t2.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with r hr
          simp [hW, not_le.2 (show (0:ℝ) < r from hr)]
        have t4 : Tendsto W (𝓝[≥] 0) (𝓝 0) := by
          rw [← Set.Ioi_insert, nhdsWithin_insert, tendsto_sup]
          refine ⟨?_, t3⟩
          rw [tendsto_pure_left]; intro s hs; rw [hz]; exact mem_of_mem_nhds hs
        exact t4.mono_left (nhdsWithin_mono _ fun y hy => hy.1)
      · refine ContinuousAt.continuousWithinAt ?_
        have : W =ᶠ[𝓝 x] fun r => (1 - Real.log r) ^ b := by
          filter_upwards [lt_mem_nhds h0] with r hr
          simp [hW, not_le.2 hr]
        rw [continuousAt_congr this]
        have hl := Real.log_nonpos h0.le hx.2
        have hne : (1 - Real.log x) ≠ 0 := by linarith
        exact (((Real.hasDerivAt_log h0.ne').const_sub 1).rpow_const (p := b) (Or.inl hne)).continuousAt
    · intro x hx
      have : W =ᶠ[𝓝 x] fun r => (1 - Real.log r) ^ b := by
        filter_upwards [lt_mem_nhds hx.1] with r hr
        simp [hW, not_le.2 hr]
      have hl := Real.log_nonpos hx.1.le hx.2.le
      have h := ((Real.hasDerivAt_log hx.1.ne').const_sub 1).rpow_const (p := b) (Or.inl (by linarith))
      refine (h.congr_of_eventuallyEq this).congr_deriv ?_
      field_simp
    · intro x hx
      have hl := Real.log_nonpos hx.1.le hx.2.le
      have h0 := hx.1
      have : 0 ≤ (1 - Real.log x) ^ (b - 1) := Real.rpow_nonneg (by linarith) _
      have : 0 ≤ -b := by linarith
      positivity
  have h2 := (h1.mono_set Set.Ioo_subset_Ioc_self).const_mul (-b)⁻¹
  have h3 : IntegrableOn (fun r : ℝ => (-b)⁻¹ * ((-b) * ((1 - Real.log r) ^ (b - 1) / r))) (Set.Ioo 0 1) := h2
  refine h3.congr_fun (fun r _ => ?_) measurableSet_Ioo
  have hb0 : b ≠ 0 := hb.ne
  field_simp

theorem dens_int {a : ℝ} (ha : a < 2) :
    IntegrableOn (fun z : ℂ => (1 - Real.log ‖z‖) ^ a * dens z) (ball 0 1) := by
  have key := (integrableOn_fun_norm_addHaar (E := ℂ) volume (r := 1)
    (f := fun r : ℝ => (1 - Real.log r) ^ a * (2 * (-Real.log r) / (1 + Real.log r ^ 2) ^ 2 / r ^ 2))).2 ?_
  · exact key
  have h := (rad_int (b := a - 2) (by linarith)).const_mul 8
  refine h.mono' ?_ ?_
  · refine Measurable.aestronglyMeasurable ?_
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    have hr0 := hr.1
    have hl := Real.log_nonpos hr.1.le hr.2.le
    set l := -Real.log r with hldef
    have hl' : Real.log r = -l := by simp [hldef]
    have hl0 : 0 ≤ l := by linarith
    rw [Complex.finrank_real_complex, hl']
    have e1 : (1 - -l) ^ (a - 2 - 1) = (1 + l) ^ a / (1 + l) ^ 3 := by
      rw [sub_neg_eq_add, show a - 2 - 1 = a - (3:ℕ) by push_cast; ring, Real.rpow_sub_natCast (by positivity)]
    have hp : 0 ≤ (1 + l) ^ a := by positivity
    rw [e1, Real.norm_of_nonneg (by rw [sub_neg_eq_add]; simp only [smul_eq_mul]; positivity), sub_neg_eq_add]
    simp only [smul_eq_mul]
    have e2 : r ^ (2 - 1) * ((1 + l) ^ a * (2 * l / (1 + (-l) ^ 2) ^ 2 / r ^ 2)) =
      (1 + l) ^ a * (2 * l / (1 + l ^ 2) ^ 2) / r := by field_simp; ring
    have e3 : 8 * ((1 + l) ^ a / (1 + l) ^ 3 / r) = (1 + l) ^ a * (8 / (1 + l) ^ 3) / r := by ring
    refine (le_of_eq e2).trans (le_trans ?_ (le_of_eq e3.symm))
    have e4 : 2 * l / (1 + l ^ 2) ^ 2 ≤ 8 / (1 + l) ^ 3 := by
     rw [div_le_div_iff₀ (by positivity) (by positivity)]
     nlinarith [sq_nonneg (l - 1), mul_nonneg hl0 (sq_nonneg (l - 1)), mul_nonneg (mul_nonneg hl0 hl0) (sq_nonneg (l - 1)),
      mul_nonneg (mul_nonneg (mul_nonneg hl0 hl0) hl0) (sq_nonneg (l - 1)), sq_nonneg (l^2 - 1), mul_nonneg hl0 hl0,
      mul_nonneg (mul_nonneg hl0 hl0) hl0, pow_nonneg hl0 4]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left e4 hp) hr0.le

/-- mass of the small disc -/
theorem mass_lower {r0 : ℝ} (h0 : 0 < r0) (h1 : 1 ≤ -Real.log r0) :
    1 / (Real.log r0) ^ 2 ≤ ∫ z in ball (0:ℂ) r0, dens z := by
  set l := -Real.log r0 with hl
  have hlr : Real.log r0 = -l := by simp [hl]
  have hr1 : r0 < 1 := by
    by_contra h
    have := Real.log_nonneg (not_lt.1 h); linarith
  set f : ℝ → ℝ := fun r : ℝ => (2 * (-Real.log r) / (1 + Real.log r ^ 2) ^ 2 / r ^ 2) with hf
  have e : ∫ z in ball (0:ℂ) r0, dens z = ∫ z : ℂ, (Set.Iio r0).indicator f ‖z‖ := by
    rw [← integral_indicator measurableSet_ball]
    congr 1; funext z
    simp [Set.indicator, hf, dens]
  have hsq : r0 ^ 2 < r0 := by nlinarith
  have hFTC : ∫ r in (r0^2)..r0, r * f r = 1 / (1 + l ^ 2) - 1 / (1 + 4 * l ^ 2) := by
    have hd : ∀ x ∈ Set.uIcc (r0^2) r0, HasDerivAt (fun r => 1 / (1 + Real.log r ^ 2)) (x * f x) x := by
      intro x hx
      rw [Set.uIcc_of_le hsq.le] at hx
      have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
      have h1' : HasDerivAt (fun r => 1 + Real.log r ^ 2) (2 * Real.log x * x⁻¹) x := by
        have := ((Real.hasDerivAt_log hx0.ne').fun_pow 2).const_add 1
        refine this.congr_deriv ?_
        push_cast; ring
      have hne : 1 + Real.log x ^ 2 ≠ 0 := by positivity
      have h := h1'.fun_inv hne
      simp only [one_div]
      refine h.congr_deriv ?_
      simp only [hf]; field_simp
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd]
    · rw [Real.log_pow, hlr]; push_cast; ring_nf
    · refine ContinuousOn.intervalIntegrable ?_
      rw [Set.uIcc_of_le hsq.le]
      intro x hx
      have hx0 : 0 < x := lt_of_lt_of_le (by positivity) hx.1
      refine ContinuousAt.continuousWithinAt ?_
      have := Real.continuousAt_log hx0.ne'
      simp only [hf]
      have hne : (1 + Real.log x ^ 2) ^ 2 ≠ 0 := by positivity
      have hne2 : x ^ 2 ≠ 0 := by positivity
      fun_prop (disch := assumption)
  have hint : IntegrableOn (fun y : ℝ => y * (Set.Iio r0).indicator f y) (Set.Ioi 0) := by
    have h3 := (integrableOn_fun_norm_addHaar (E := ℂ) volume (r := r0) (f := f)).1
      (((dens_int (a := 0) (by norm_num)).mono_set (ball_subset_ball hr1.le)).congr_fun
        (fun z _ => by simp [dens, hf]) measurableSet_ball)
    rw [Complex.finrank_real_complex] at h3
    rw [← integrable_indicator_iff measurableSet_Ioo] at h3
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine h3.congr (Eventually.of_forall fun y => ?_)
    simp only [Set.indicator, Set.mem_Ioo, Set.mem_Ioi, Set.mem_Iio]
    by_cases h4 : 0 < y <;> by_cases h5 : y < r0 <;> simp [h4, h5]
  have hpol := integral_fun_norm_addHaar (E := ℂ) volume ((Set.Iio r0).indicator f)
  rw [e, hpol, Complex.finrank_real_complex]
  have hge : ∫ r in (r0^2)..r0, r * f r ≤ ∫ y in Set.Ioi (0:ℝ), y ^ (2 - 1) • (Set.Iio r0).indicator f y := by
    rw [intervalIntegral.integral_of_le hsq.le, integral_Ioc_eq_integral_Ioo]
    have e5 : ∫ r in Set.Ioo (r0^2) r0, r * f r = ∫ r in Set.Ioo (r0^2) r0, r * (Set.Iio r0).indicator f r := by
      refine setIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
      simp [hy.2]
    rw [e5]
    simp only [smul_eq_mul, show 2 - 1 = 1 from rfl, pow_one]
    refine setIntegral_mono_set hint ?_ (Eventually.of_forall fun y (hy : y ∈ Set.Ioo (r0^2) r0) => lt_trans (by positivity) hy.1)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy0 : 0 < y := hy
    by_cases h5 : y < r0
    · have := Real.log_nonpos hy0.le (h5.trans hr1).le
      have h6 : 0 ≤ -Real.log y := by linarith
      simp only [Set.indicator, Set.mem_Iio, h5, if_true, hf, Pi.zero_apply]; positivity
    · simp [h5]
  rw [hFTC] at hge
  have hv : volume.real (ball (0:ℂ) 1) = Real.pi := by
    simp [Measure.real, Complex.volume_ball]
  rw [hv, hlr, neg_sq]
  have hl0 : 0 < l := by linarith
  have hpi := Real.pi_gt_three
  have h7 : 1 / l ^ 2 ≤ 2 * (3 * (1 / (1 + l ^ 2) - 1 / (1 + 4 * l ^ 2))) := by
    have : 1 / (1 + l ^ 2) - 1 / (1 + 4 * l ^ 2) = 3 * l ^ 2 / ((1 + l^2) * (1 + 4 * l^2)) := by
      field_simp; ring
    rw [this, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_self_nonneg (l^2 - 1), sq_nonneg l, mul_nonneg (sub_nonneg.2 h1) (by linarith : (0:ℝ) ≤ l + 1)]
  have h8 : 0 ≤ 1 / (1 + l ^ 2) - 1 / (1 + 4 * l ^ 2) := by
    have : 0 < 1 / l ^ 2 := by positivity
    nlinarith
  set X := ∫ y in Set.Ioi (0:ℝ), y ^ (2 - 1) • (Set.Iio r0).indicator f y
  simp only [nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
  nlinarith

end
end HE

namespace HE
section
open MeasureTheory Filter Topology Laplacian Metric
open scoped ENNReal Convolution
open OMA.S_arxiv_2510_16412_c2

noncomputable def tt (ρ : ℝ) (z : ℂ) : ℝ := z.re ^ 2 + z.im ^ 2 + ρ
noncomputable def psi (ρ : ℝ) (z : ℂ) : ℝ := 2⁻¹ * Real.log (tt ρ z) - 2⁻¹ * Real.log (1 + ρ)

theorem tt_eq (ρ : ℝ) (z : ℂ) : tt ρ z = ‖z‖ ^ 2 + ρ := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, tt]; ring

theorem tt_pos {ρ : ℝ} (h : 0 < ρ) (z : ℂ) : 0 < tt ρ z := by rw [tt_eq]; positivity

theorem tt_cd (ρ : ℝ) {n : WithTop ℕ∞} : ContDiff ℝ n (tt ρ) := by
  have h1 : ContDiff ℝ n (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have h2 : ContDiff ℝ n (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  exact ((h1.pow 2).add (h2.pow 2)).add contDiff_const

theorem psi_cd {ρ : ℝ} (h : 0 < ρ) {n : WithTop ℕ∞} : ContDiff ℝ n (psi ρ) := by
  exact (contDiff_const.mul ((tt_cd ρ).log fun z => (tt_pos h z).ne')).sub contDiff_const

theorem re_D (a z : ℂ) : D a (fun z : ℂ => z.re) z = a.re := by
  have : fderiv ℝ (fun z : ℂ => z.re) z = Complex.reCLM := Complex.reCLM.hasFDerivAt.fderiv
  simp [D, this]
theorem im_D (a z : ℂ) : D a (fun z : ℂ => z.im) z = a.im := by
  have : fderiv ℝ (fun z : ℂ => z.im) z = Complex.imCLM := Complex.imCLM.hasFDerivAt.fderiv
  simp [D, this]

theorem tt_hasF (ρ : ℝ) (z : ℂ) : HasFDerivAt (tt ρ)
    ((2 * z.re) • Complex.reCLM + (2 * z.im) • Complex.imCLM) z := by
  have h1 : HasFDerivAt (fun z : ℂ => z.re) Complex.reCLM z := Complex.reCLM.hasFDerivAt
  have h2 : HasFDerivAt (fun z : ℂ => z.im) Complex.imCLM z := Complex.imCLM.hasFDerivAt
  have e : tt ρ = fun z : ℂ => z.re * z.re + z.im * z.im + ρ := by funext z; simp only [tt]; ring
  rw [e]
  have := ((h1.mul h1).add (h2.mul h2)).add_const ρ
  refine this.congr_fderiv ?_
  ext <;> simp <;> ring

theorem tt_D (ρ : ℝ) (a z : ℂ) : D a (tt ρ) z = 2 * (z.re * a.re + z.im * a.im) := by
  unfold D; rw [(tt_hasF ρ z).fderiv]; simp; ring

theorem psi_D {ρ : ℝ} (h : 0 < ρ) (a z : ℂ) :
    D a (psi ρ) z = (tt ρ z)⁻¹ * (z.re * a.re + z.im * a.im) := by
  have h1 := (((tt_hasF ρ z).log (tt_pos h z).ne').const_mul 2⁻¹).sub_const (2⁻¹ * Real.log (1 + ρ))
  have h2 : fderiv ℝ (psi ρ) z = _ := h1.fderiv
  unfold D; rw [h2]; simp; ring

theorem psi_lap {ρ : ℝ} (h : 0 < ρ) (z : ℂ) : (Δ (psi ρ)) z = 2 * ρ / tt ρ z ^ 2 := by
  have hinv : ∀ a : ℂ, D a (fun z => (tt ρ z)⁻¹) z = - (tt ρ z ^ 2)⁻¹ * (2 * (z.re * a.re + z.im * a.im)) := by
    intro a
    have h1 := (hasDerivAt_inv (tt_pos h z).ne').comp_hasFDerivAt z (tt_hasF ρ z)
    have h2 : fderiv ℝ (fun z => (tt ρ z)⁻¹) z = _ := h1.fderiv
    unfold D; rw [h2]; simp; ring
  have hcd : ContDiff ℝ 1 (fun z => (tt ρ z)⁻¹) := (tt_cd ρ).inv fun z => (tt_pos h z).ne'
  have h1 : D 1 (psi ρ) = fun z => (tt ρ z)⁻¹ * z.re := by funext w; rw [psi_D h]; simp
  have h2 : D Complex.I (psi ρ) = fun z => (tt ρ z)⁻¹ * z.im := by funext w; rw [psi_D h]; simp
  have hre : ContDiff ℝ 1 (fun z : ℂ => z.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ 1 (fun z : ℂ => z.im) := Complex.imCLM.contDiff
  rw [lap_eq (psi_cd h), h1, h2, D_mul hcd hre, D_mul hcd him,
    re_D, im_D, hinv, hinv]
  have := (tt_pos h z).ne'
  have e : tt ρ z = z.re ^ 2 + z.im ^ 2 + ρ := rfl
  field_simp
  simp
  rw [e]; ring

theorem psi_grad {ρ : ℝ} (h : 0 < ρ) (z : ℂ) :
    D 1 (psi ρ) z ^ 2 + D Complex.I (psi ρ) z ^ 2 = ‖z‖ ^ 2 / tt ρ z ^ 2 := by
  rw [psi_D h, psi_D h, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  have := (tt_pos h z).ne'
  field_simp; simp

theorem psi_eq {ρ : ℝ} (h : 0 < ρ) (z : ℂ) : - psi ρ z = 2⁻¹ * Real.log ((1 + ρ) / tt ρ z) := by
  rw [Real.log_div (by positivity) (tt_pos h z).ne', psi]; ring

theorem psi_nonpos {ρ : ℝ} (h : 0 < ρ) {z : ℂ} (hz : ‖z‖ ≤ 1) : psi ρ z ≤ 0 := by
  have h1 : tt ρ z ≤ 1 + ρ := by rw [tt_eq]; nlinarith [norm_nonneg z]
  have := Real.log_le_log (tt_pos h z) h1
  unfold psi; linarith

theorem psi_le_R {ρ : ℝ} (h : 0 < ρ) (z : ℂ) : - psi ρ z ≤ 2⁻¹ * Real.log ((1 + ρ) / ρ) := by
  rw [psi_eq h]
  have h1 : ρ ≤ tt ρ z := by rw [tt_eq]; nlinarith [sq_nonneg ‖z‖]
  have := Real.log_le_log (div_pos (by positivity) (tt_pos h z)) (div_le_div_of_nonneg_left (show 0 ≤ 1 + ρ by positivity) h h1)
  linarith

theorem psi_le_L {ρ : ℝ} (h : 0 < ρ) {z : ℂ} (hz : ‖z‖ ≤ 1) (h0 : z ≠ 0) : - psi ρ z ≤ - Real.log ‖z‖ := by
  rw [psi_eq h]
  have hn : 0 < ‖z‖ := norm_pos_iff.2 h0
  have h1 : (1 + ρ) / tt ρ z ≤ (‖z‖ ^ 2)⁻¹ := by
    rw [div_le_iff₀ (tt_pos h z), tt_eq, inv_mul_eq_div, le_div_iff₀ (by positivity)]
    nlinarith [mul_nonneg h.le (show 0 ≤ 1 - ‖z‖ ^ 2 by nlinarith)]
  have := Real.log_le_log (div_pos (by positivity) (tt_pos h z)) h1
  rw [Real.log_inv, Real.log_pow] at this
  push_cast at this; linarith

theorem psi_ge {ρ : ℝ} (h : 0 < ρ) {z : ℂ} (hz : ‖z‖ ^ 2 ≤ ρ) :
    2⁻¹ * Real.log ((1 + ρ) / ρ) - 1 ≤ - psi ρ z := by
  rw [psi_eq h]
  have h1 : tt ρ z ≤ 2 * ρ := by rw [tt_eq]; linarith
  have := Real.log_le_log (tt_pos h z) h1
  rw [Real.log_mul (by norm_num) h.ne'] at this
  rw [Real.log_div (by positivity) (tt_pos h z).ne', Real.log_div (by positivity) h.ne']
  have := Real.log_two_lt_d9
  linarith

theorem psi_submean {ρ : ℝ} (h : 0 < ρ) (c : ℂ) {r : ℝ} (hr : 0 < r) :
    psi ρ c ≤ Real.circleAverage (psi ρ) c r := by
  have tc := tt_pos h c
  set K : ℝ := Real.sqrt (tt ρ c) * Real.sqrt ρ with hK
  have hKpos : 0 < K := by positivity
  set g : ℂ → ℂ := fun z => ((starRingEnd ℂ) c * z + (ρ:ℂ)) / (K:ℂ) with hg
  have hgan : AnalyticOnNhd ℂ g (closedBall c |r|) := by
    have : Differentiable ℂ g := by
      intro z; simp only [hg]; fun_prop
    exact fun z _ => this.analyticAt z
  have hgc : ‖g c‖ = Real.sqrt (tt ρ c) / Real.sqrt ρ := by
    have e : (starRingEnd ℂ) c * c + (ρ:ℂ) = ((tt ρ c : ℝ) : ℂ) := by
      rw [tt_eq, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    simp only [hg]
    rw [e, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg tc.le, Real.norm_of_nonneg hKpos.le, hK]
    have := Real.mul_self_sqrt tc.le
    field_simp; nlinarith
  have hgc0 : g c ≠ 0 := by rw [← norm_pos_iff, hgc]; positivity
  have hJ := AnalyticOnNhd.circleAverage_log_norm hr.ne' hgan hgc0
  have hle1 : Real.log ‖g c‖ ≤ Real.circleAverage (fun z => Real.log ‖g z‖) c r := by
    rw [hJ]
    have : 0 ≤ ∑ᶠ u, (MeromorphicOn.divisor g (closedBall c |r|) u : ℝ) * Real.log (r * ‖c - u‖⁻¹) := by
      refine finsum_nonneg fun u => ?_
      by_cases hu : u ∈ closedBall c |r|
      · refine mul_nonneg ?_ ?_
        · exact_mod_cast (MeromorphicOn.AnalyticOnNhd.divisor_nonneg hgan) u
        · by_cases hcu : ‖c - u‖ = 0
          · rw [hcu]; simp
          · have h2 : ‖c - u‖ ≤ r := by
              rw [mem_closedBall, dist_eq_norm, norm_sub_rev, abs_of_pos hr] at hu; exact hu
            refine Real.log_nonneg ?_
            have : 0 < ‖c - u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hcu)
            rw [← div_eq_mul_inv, le_div_iff₀ this]; linarith
      · rw [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]; simp
    linarith
  have hlogtt : ∀ z, Real.log (Real.sqrt (tt ρ z) / Real.sqrt ρ) = psi ρ z + (2⁻¹ * Real.log (1 + ρ) - 2⁻¹ * Real.log ρ) := by
    intro z
    have := tt_pos h z
    rw [Real.log_div (by positivity) (by positivity), Real.log_sqrt this.le, Real.log_sqrt h.le, psi]; ring
  have hle2 : ∀ z, Real.log ‖g z‖ ≤ psi ρ z + (2⁻¹ * Real.log (1 + ρ) - 2⁻¹ * Real.log ρ) := by
    intro z
    rw [← hlogtt]
    have tz := tt_pos h z
    have h1 : 1 ≤ Real.sqrt (tt ρ z) / Real.sqrt ρ := by
      rw [le_div_iff₀ (by positivity), one_mul]
      exact Real.sqrt_le_sqrt (by rw [tt_eq]; nlinarith [sq_nonneg ‖z‖])
    by_cases h0 : ‖g z‖ = 0
    · rw [h0, Real.log_zero]; exact Real.log_nonneg h1
    · refine Real.log_le_log (lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)) ?_
      simp only [hg]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hKpos.le, hK, div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : ‖(starRingEnd ℂ) c * z + (ρ:ℂ)‖ ≤ ‖c‖ * ‖z‖ + ρ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg h.le]
      have h4 : ‖c‖ * ‖z‖ + ρ ≤ Real.sqrt (tt ρ z) * Real.sqrt (tt ρ c) := by
        rw [← Real.sqrt_mul tz.le]
        refine Real.le_sqrt_of_sq_le ?_
        rw [tt_eq, tt_eq]; nlinarith [mul_nonneg h.le (sq_nonneg (‖c‖ - ‖z‖))]
      have := Real.sqrt_nonneg ρ
      calc _ ≤ (Real.sqrt (tt ρ z) * Real.sqrt (tt ρ c)) * Real.sqrt ρ := by gcongr; exact h3.trans h4
        _ = _ := by ring
  have hcont : Continuous (psi ρ) := (psi_cd h (n := 0)).continuous
  have i1 : CircleIntegrable (fun z => Real.log ‖g z‖) c r :=
    MeromorphicOn.circleIntegrable_log_norm fun z hz => (hgan z (sphere_subset_closedBall hz)).meromorphicAt
  have i2 : CircleIntegrable (psi ρ) c r := hcont.continuousOn.circleIntegrable hr.le
  have i3 : CircleIntegrable (fun z => psi ρ z + (2⁻¹ * Real.log (1 + ρ) - 2⁻¹ * Real.log ρ)) c r :=
    (hcont.add continuous_const).continuousOn.circleIntegrable hr.le
  have h5 := Real.circleAverage_mono i1 i3 (fun z _ => hle2 z)
  rw [Real.circleAverage_fun_add i2 (circleIntegrable_const _ _ _), Real.circleAverage_const] at h5
  have h6 := hlogtt c
  rw [← hgc] at h6
  linarith

noncomputable def psiMA (ρ : ℝ) : Measure ℂ :=
  (volume.restrict Disc).withDensity (fun z => ENNReal.ofReal ((2 * Real.pi)⁻¹ * (2 * ρ / tt ρ z ^ 2)))

theorem disc_meas : MeasurableSet Disc := measurableSet_ball

theorem psi_test {ρ : ℝ} (h : 0 < ρ) : IsTest (psi ρ) (psiMA ρ) := by
  have hcont : Continuous (psi ρ) := (psi_cd h (n := 0)).continuous
  have hnn : ∀ z, 0 ≤ (2 * Real.pi)⁻¹ * (2 * ρ / tt ρ z ^ 2) := fun z => by
    have := tt_pos h z; positivity
  have hdc : Continuous fun z => (2 * Real.pi)⁻¹ * (2 * ρ / tt ρ z ^ 2) := by
    refine continuous_const.mul (continuous_const.div ((tt_cd ρ (n := 0)).continuous.pow 2) fun z => ?_)
    have := tt_pos h z; positivity
  refine ⟨hcont.upperSemicontinuous.upperSemicontinuousOn _, fun c r hr _ => psi_submean h c hr,
    ⟨2⁻¹ * Real.log ((1 + ρ) / ρ), fun z hz => ?_⟩, fun z hz => psi_nonpos h (by simpa [Disc] using le_of_lt (by simpa [Disc] using hz)), fun ζ hζ => ?_, ⟨?_, ?_⟩, ?_⟩
  · rw [abs_of_nonpos (psi_nonpos h (le_of_lt (by simpa [Disc] using hz)))]; exact psi_le_R h z
  · have : psi ρ ζ = 0 := by rw [psi, tt_eq, hζ]; norm_num
    rw [← this]; exact hcont.continuousAt.continuousWithinAt
  · rw [psiMA, withDensity_apply _ disc_meas.compl, Measure.restrict_restrict disc_meas.compl]; simp
  · intro θ hθ hc hsupp
    have h2 : ContDiff ℝ 2 θ := hθ.of_le (by norm_cast)
    have hz : ∀ z ∉ Disc, θ z = 0 := fun z hz => image_eq_zero_of_notMem_tsupport fun h' => hz (hsupp h')
    have hlz : ∀ z ∉ Disc, (Δ θ) z = 0 := by
      intro z hz
      have : θ =ᶠ[𝓝 z] fun _ => (0:ℝ) := by
        have h3 : z ∉ tsupport θ := fun h' => hz (hsupp h')
        exact notMem_tsupport_iff_eventuallyEq.1 h3
      have h4 := (InnerProductSpace.laplacian_congr_nhds this).eq_of_nhds
      rw [h4]; simp
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by rw [hlz z hz, mul_zero])]
    have h5 := ibp h2 (psi_cd h) hc
    have h6 : ∫ z, psi ρ z * (Δ θ) z = ∫ z, θ z * (Δ (psi ρ)) z := by
      rw [h5]; congr 1; funext z; ring
    rw [h6, psiMA, integral_withDensity_eq_integral_toReal_smul (by exact hdc.measurable.ennreal_ofReal)
      (Eventually.of_forall fun z => ENNReal.ofReal_lt_top),
      setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz' => by rw [hz z hz', smul_zero]), ← integral_const_mul]
    congr 1; funext z
    rw [ENNReal.toReal_ofReal (hnn z), psi_lap h, smul_eq_mul]
    have := Real.pi_pos
    field_simp
  · rw [psiMA, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hb : ∀ z, (2 * Real.pi)⁻¹ * (2 * ρ / tt ρ z ^ 2) ≤ (2 * Real.pi)⁻¹ * (2 * ρ / ρ ^ 2) := by
      intro z
      have h1 : ρ ≤ tt ρ z := by rw [tt_eq]; nlinarith [sq_nonneg ‖z‖]
      have := tt_pos h z
      gcongr
    calc _ ≤ ∫⁻ z in Disc, ENNReal.ofReal ((2 * Real.pi)⁻¹ * (2 * ρ / ρ ^ 2)) :=
          lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hb z)
      _ < ⊤ := by
          rw [setLIntegral_const]
          exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top

end
end HE

namespace HE
section
open MeasureTheory Filter Topology Laplacian Metric
open scoped ENNReal Convolution
open OMA.S_arxiv_2510_16412_c2

theorem discM : MeasurableSet Disc := measurableSet_ball
theorem mem_disc {z : ℂ} : z ∈ Disc ↔ ‖z‖ < 1 := by simp [Disc]

noncomputable def vv (u : ℂ → ℝ) : ℂ → ℝ := Disc.indicator (fun z => - u z)

theorem vv_in {u : ℂ → ℝ} {z : ℂ} (hz : z ∈ Disc) : vv u z = - u z := Set.indicator_of_mem hz _
theorem vv_out {u : ℂ → ℝ} {z : ℂ} (hz : z ∉ Disc) : vv u z = 0 := Set.indicator_of_notMem hz _

theorem vv_nonneg {u : ℂ → ℝ} {ν : Measure ℂ} (hT : IsTest u ν) (z : ℂ) : 0 ≤ vv u z := by
  by_cases hz : z ∈ Disc
  · rw [vv_in hz]; linarith [hT.nonpos z hz]
  · rw [vv_out hz]

theorem vv_bdd {u : ℂ → ℝ} {ν : Measure ℂ} (hT : IsTest u ν) : ∃ B, 0 < B ∧ ∀ z, vv u z ≤ B := by
  obtain ⟨B, hB⟩ := hT.bounded
  refine ⟨|B| + 1, by positivity, fun z => ?_⟩
  by_cases hz : z ∈ Disc
  · rw [vv_in hz]; have := hB z hz; have := neg_abs_le (u z); have := le_abs_self B; linarith
  · rw [vv_out hz]; positivity

theorem u_meas {u : ℂ → ℝ} {ν : Measure ℂ} (hT : IsTest u ν) : Measurable (Disc.domRestrict u) :=
  (upperSemicontinuousOn_iff_restrict.2 hT.usc).measurable

theorem vv_meas {u : ℂ → ℝ} {ν : Measure ℂ} (hT : IsTest u ν) : Measurable (vv u) := by
  refine measurable_of_restrict_of_restrict_compl discM ?_ ?_
  · have : Disc.domRestrict (vv u) = fun z => - Disc.domRestrict u z := by
      funext z; exact vv_in z.2
    rw [this]; exact (u_meas hT).neg
  · have : (Discᶜ).domRestrict (vv u) = fun _ => 0 := by
      funext z; exact vv_out z.2
    rw [this]; exact measurable_const

theorem vv_int {u : ℂ → ℝ} {ν : Measure ℂ} (hT : IsTest u ν) : Integrable (vv u) := by
  obtain ⟨B, hB, h⟩ := vv_bdd hT
  have h1 : Integrable (Disc.indicator fun _ : ℂ => B) :=
    (integrable_indicator_iff discM).2 (integrableOn_const measure_ball_lt_top.ne)
  refine h1.mono' (vv_meas hT).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (vv_nonneg hT z)]
  by_cases hz : z ∈ Disc
  · rw [Set.indicator_of_mem hz]; exact h z
  · rw [Set.indicator_of_notMem hz, vv_out hz]

theorem vv_circ {u : ℂ → ℝ} {ν : Measure ℂ} (hT : IsTest u ν) {w : ℂ} {r : ℝ} (hr : 0 < r)
    (hb : closedBall w r ⊆ Disc) : Real.circleAverage (vv u) w r ≤ vv u w := by
  have h1 : Real.circleAverage (vv u) w r = Real.circleAverage (fun z => - u z) w r := by
    refine Real.circleAverage_congr_sphere fun z hz => vv_in (hb ?_)
    rw [abs_of_pos hr] at hz; exact sphere_subset_closedBall hz
  have h2 : Real.circleAverage (fun z => - u z) w r = - Real.circleAverage u w r := by
    simp [Real.circleAverage]
  rw [h1, h2, vv_in (hb (mem_closedBall_self hr.le))]
  linarith [hT.submean w r hr hb]

theorem ball_mean {v : ℂ → ℝ} (hv : Measurable v) (h0 : ∀ z, 0 ≤ v z) {B : ℝ} (hB : ∀ z, v z ≤ B) {w : ℂ} {r : ℝ}
    (hr : 0 < r) (hm : ∀ s, 0 < s → s < r → Real.circleAverage v w s ≤ v w) :
    ∫ z in ball w r, v z ≤ Real.pi * r ^ 2 * v w := by
  have key : ∫⁻ z in ball w r, ENNReal.ofReal (v z) ≤ ∫⁻ z in ball (0:ℂ) r, ENNReal.ofReal (v w) := by
    have e1 : ∫⁻ z in ball w r, ENNReal.ofReal (v z) =
        ∫⁻ z, (ball (0:ℂ) r).indicator (fun z => ENNReal.ofReal (v (w + z))) z := by
      rw [← lintegral_indicator measurableSet_ball, ← lintegral_add_left_eq_self _ w]
      congr 1; funext z
      simp [Set.indicator]
    rw [e1, ← lintegral_indicator measurableSet_ball, ← Complex.lintegral_comp_polarCoord_symm,
      ← Complex.lintegral_comp_polarCoord_symm]
    have ht : polarCoord.target = Set.Ioi (0:ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi := rfl
    rw [ht, Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hms : Measurable (fun p : ℝ × ℝ => Complex.polarCoord.symm p) := by
      have : (fun p : ℝ × ℝ => Complex.polarCoord.symm p) = fun p => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) := by
        funext p; exact Complex.polarCoord_symm_apply p
      rw [this]; fun_prop
    rw [lintegral_prod, lintegral_prod]
    · refine setLIntegral_mono' measurableSet_Ioi fun s hs => ?_
      have hs0 : 0 < s := hs
      by_cases hsr : s < r
      · have hmem : ∀ θ : ℝ, Complex.polarCoord.symm (s, θ) ∈ ball (0:ℂ) r := fun θ => by
          rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm]; simpa [abs_of_pos hs0] using hsr
        have hcm : ∀ θ : ℝ, w + Complex.polarCoord.symm (s, θ) = circleMap w s θ := fun θ => by
          rw [Complex.polarCoord_symm_apply, circleMap, Complex.exp_mul_I]; push_cast; ring
        simp only [Set.indicator_of_mem (hmem _), hcm, smul_eq_mul]
        have hcmeas : Measurable fun θ : ℝ => v (circleMap w s θ) := hv.comp (continuous_circleMap w s).measurable
        rw [lintegral_const_mul _ hcmeas.ennreal_ofReal, lintegral_const_mul _ measurable_const]
        refine mul_le_mul' le_rfl ?_
        have hpi := Real.pi_pos
        have hii : IntegrableOn (fun θ : ℝ => v (circleMap w s θ)) (Set.Ioo (-Real.pi) Real.pi) := by
          refine Measure.integrableOn_of_bounded (M := B) (by simp) hcmeas.aestronglyMeasurable ?_
          exact Eventually.of_forall fun θ => by rw [Real.norm_of_nonneg (h0 _)]; exact hB _
        rw [← ofReal_integral_eq_lintegral_ofReal hii (Eventually.of_forall fun θ => h0 _)]
        have e2 : ∫ θ in Set.Ioo (-Real.pi) Real.pi, v (circleMap w s θ) = 2 * Real.pi * Real.circleAverage v w s := by
          rw [Real.circleAverage_eq_integral_add (-Real.pi),
            intervalIntegral.integral_comp_add_right (fun θ => v (circleMap w s θ)), smul_eq_mul, ← integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le (by linarith)]
          rw [show 0 + -Real.pi = -Real.pi by ring, show 2 * Real.pi + -Real.pi = Real.pi by ring]
          field_simp
        rw [e2, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, ← ENNReal.ofReal_mul (h0 _)]
        refine ENNReal.ofReal_le_ofReal ?_
        nlinarith [hm s hs0 hsr]
      · have hmem : ∀ θ : ℝ, Complex.polarCoord.symm (s, θ) ∉ ball (0:ℂ) r := fun θ => by
          rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm]; simpa [abs_of_pos hs0] using hsr
        simp only [Set.indicator_of_notMem (hmem _)]; simp
    · refine Measurable.aemeasurable ?_
      exact (measurable_fst.ennreal_ofReal).smul ((measurable_const.indicator measurableSet_ball).comp hms)
    · refine Measurable.aemeasurable ?_
      exact (measurable_fst.ennreal_ofReal).smul
        (((hv.comp (measurable_const.add measurable_id)).ennreal_ofReal.indicator measurableSet_ball).comp hms)
  have hi : IntegrableOn v (ball w r) := by
    refine Measure.integrableOn_of_bounded (M := B) measure_ball_lt_top.ne hv.aestronglyMeasurable ?_
    exact Eventually.of_forall fun θ => by rw [Real.norm_of_nonneg (h0 _)]; exact hB _
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun z => h0 z), setLIntegral_const, Complex.volume_ball,
    ] at key
  have e3 : ENNReal.ofReal (v w) * (ENNReal.ofReal r ^ 2 * (NNReal.pi : ℝ≥0∞)) = ENNReal.ofReal (Real.pi * r ^ 2 * v w) := by
    have : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
      rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    rw [this, ← ENNReal.ofReal_pow hr.le, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (h0 _)]
    congr 1; ring
  rw [e3] at key
  have := Real.pi_pos
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by positivity) (h0 _))).1 key

noncomputable def bmp (ε : ℝ) (hε : 0 < ε) : ContDiffBump (0:ℂ) := ⟨ε / 2, ε, by positivity, by linarith⟩
noncomputable def NN (ε : ℝ) (hε : 0 < ε) : ℂ → ℝ := (bmp ε hε).normed volume

theorem NN_nonneg (ε : ℝ) (hε : 0 < ε) (z : ℂ) : 0 ≤ NN ε hε z := (bmp ε hε).nonneg_normed z
theorem NN_cd (ε : ℝ) (hε : 0 < ε) : ContDiff ℝ (⊤ : ℕ∞) (NN ε hε) := (bmp ε hε).contDiff_normed
theorem NN_cs (ε : ℝ) (hε : 0 < ε) : HasCompactSupport (NN ε hε) := (bmp ε hε).hasCompactSupport_normed
theorem NN_ts (ε : ℝ) (hε : 0 < ε) : tsupport (NN ε hε) = closedBall 0 ε := (bmp ε hε).tsupport_normed_eq
theorem NN_zero (ε : ℝ) (hε : 0 < ε) {z : ℂ} (hz : ε ≤ ‖z‖) : NN ε hε z = 0 := by
  by_contra h
  have : z ∈ Function.support (NN ε hε) := h
  rw [NN, (bmp ε hε).support_normed_eq] at this
  have h2 : ‖z‖ < ε := by simpa [bmp] using this
  linarith
theorem NN_one (ε : ℝ) (hε : 0 < ε) : ∫ z, NN ε hε z = 1 := (bmp ε hε).integral_normed
theorem NN_cont (ε : ℝ) (hε : 0 < ε) : Continuous (NN ε hε) := (NN_cd ε hε).continuous
theorem NN_int (ε : ℝ) (hε : 0 < ε) : Integrable (NN ε hε) := (NN_cont ε hε).integrable_of_hasCompactSupport (NN_cs ε hε)
theorem NN_le (ε : ℝ) (hε : 0 < ε) (z : ℂ) : NN ε hε z ≤ 4 / (Real.pi * ε ^ 2) := by
  have h := (bmp ε hε).normed_le_div_measure_closedBall_rIn volume z
  have e : volume.real (closedBall (0:ℂ) (bmp ε hε).rIn) = Real.pi * (ε / 2) ^ 2 := by
    have : (bmp ε hε).rIn = ε / 2 := rfl
    rw [this, Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (by positivity)]
    simp; ring
  rw [e] at h
  refine h.trans (le_of_eq ?_)
  have := Real.pi_pos
  field_simp; norm_num

noncomputable def vs (ε : ℝ) (hε : 0 < ε) (u : ℂ → ℝ) : ℂ → ℝ :=
  (vv u) ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (NN ε hε)

theorem vs_eq (ε : ℝ) (hε : 0 < ε) (u : ℂ → ℝ) (z : ℂ) : vs ε hε u z = ∫ t, vv u t * NN ε hε (z - t) := rfl

theorem vs_cd {u : ℂ → ℝ} {ν : Measure ℂ} (hT : IsTest u ν) (ε : ℝ) (hε : 0 < ε) : ContDiff ℝ 2 (vs ε hε u) := by
  exact_mod_cast (NN_cs ε hε).contDiff_convolution_right (n := 2) (ContinuousLinearMap.mul ℝ ℝ) (vv_int hT).locallyIntegrable
    ((NN_cd ε hε).of_le (by norm_cast))

theorem vs_nonneg {u : ℂ → ℝ} {ν : Measure ℂ} (hT : IsTest u ν) (ε : ℝ) (hε : 0 < ε) (z : ℂ) : 0 ≤ vs ε hε u z :=
  integral_nonneg fun t => mul_nonneg (vv_nonneg hT t) (NN_nonneg ε hε _)

theorem vs_integrand {u : ℂ → ℝ} {ν : Measure ℂ} (hT : IsTest u ν) (ε : ℝ) (hε : 0 < ε) (z : ℂ) :
    Integrable (fun t => vv u t * NN ε hε (z - t)) :=
  (NN_cs ε hε).convolutionExists_right (ContinuousLinearMap.mul ℝ ℝ) (vv_int hT).locallyIntegrable (NN_cont ε hε) z

theorem NN_shift (ε : ℝ) (hε : 0 < ε) (z : ℂ) : ∫ t, NN ε hε (z - t) = 1 := by
  rw [integral_sub_left_eq_self (fun t => NN ε hε t), NN_one]

theorem vs_le {u : ℂ → ℝ} {ν : Measure ℂ} (hT : IsTest u ν) (ε : ℝ) (hε : 0 < ε) {z w : ℂ}
    (hw : closedBall w (2 * ε) ⊆ Disc) (hzw : ‖z - w‖ < ε) : vs ε hε u z ≤ 16 * vv u w := by
  obtain ⟨B, hB, hvB⟩ := vv_bdd hT
  have h1 := ball_mean (vv_meas hT) (vv_nonneg hT) hvB (w := w) (r := 2 * ε) (by positivity)
    (fun s hs hsr => vv_circ hT hs ((closedBall_subset_closedBall hsr.le).trans hw))
  have hpi := Real.pi_pos
  rw [vs_eq]
  calc ∫ t, vv u t * NN ε hε (z - t) ≤ ∫ t, (ball w (2*ε)).indicator (fun t => vv u t * (4 / (Real.pi * ε ^ 2))) t := by
        refine integral_mono (vs_integrand hT ε hε z)
          ((integrable_indicator_iff measurableSet_ball).2 ((vv_int hT).integrableOn.mul_const _)) fun t => ?_
        by_cases ht : t ∈ ball w (2*ε)
        · simp only [Set.indicator_of_mem ht]
          exact mul_le_mul_of_nonneg_left (NN_le ε hε _) (vv_nonneg hT t)
        · simp only [Set.indicator_of_notMem ht]
          rw [NN_zero ε hε, mul_zero]
          rw [mem_ball, dist_eq_norm, not_lt] at ht
          have : ‖t - w‖ ≤ ‖z - t‖ + ‖z - w‖ := by
            have := norm_sub_le (z - w) (z - t)
            rw [show z - w - (z - t) = t - w by ring] at this; linarith
          linarith
    _ = (∫ t in ball w (2*ε), vv u t) * (4 / (Real.pi * ε ^ 2)) := by
        rw [integral_indicator measurableSet_ball, integral_mul_const]
    _ ≤ (Real.pi * (2*ε) ^ 2 * vv u w) * (4 / (Real.pi * ε ^ 2)) := by gcongr
    _ = 16 * vv u w := by field_simp; ring

theorem vs_small {u : ℂ → ℝ} {ν : Measure ℂ} (hT : IsTest u ν) (ε : ℝ) (hε : 0 < ε) {δ s : ℝ} (hδ : 0 < δ)
    (hs : ∀ z, 1 - s < ‖z‖ → vv u z ≤ δ) {z : ℂ} (hz : 1 - s + ε ≤ ‖z‖) : vs ε hε u z ≤ δ := by
  rw [vs_eq]
  calc ∫ t, vv u t * NN ε hε (z - t) ≤ ∫ t, δ * NN ε hε (z - t) := by
        refine integral_mono (vs_integrand hT ε hε z) (((NN_int ε hε).comp_sub_left z).const_mul δ) fun t => ?_
        by_cases ht : ‖z - t‖ < ε
        · refine mul_le_mul_of_nonneg_right (hs t ?_) (NN_nonneg ε hε _)
          have := norm_sub_norm_le z t; linarith
        · simp only [NN_zero ε hε (not_lt.1 ht), mul_zero, le_refl]
    _ = δ := by rw [integral_const_mul, NN_shift, mul_one]

theorem vs_lap {u : ℂ → ℝ} {ν : Measure ℂ} (hT : IsTest u ν) (ε : ℝ) (hε : 0 < ε) {z : ℂ} (hz : ‖z‖ + ε < 1) :
    (Δ (vs ε hε u)) z = - (2 * Real.pi * ∫ w, NN ε hε (z - w) ∂ν) := by
  have hN2 : ContDiff ℝ 2 (NN ε hε) := (NN_cd ε hε).of_le (by norm_cast)
  have h1 := lap_conv (vv_int hT).locallyIntegrable hN2 (NN_cs ε hε) z
  have hc : HasCompactSupport (fun t => NN ε hε (z - t)) :=
    (NN_cs ε hε).comp_homeomorph (Homeomorph.subLeft z)
  have hts : tsupport (fun t => NN ε hε (z - t)) ⊆ Disc := by
    have h3 : tsupport (fun t => NN ε hε (z - t)) ⊆ closedBall z ε := by
      refine closure_minimal (fun t ht => ?_) isClosed_closedBall
      rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
      by_contra h4
      exact ht (NN_zero ε hε (not_le.1 h4).le)
    refine h3.trans fun t ht => ?_
    rw [mem_closedBall, dist_eq_norm] at ht
    rw [mem_disc]
    have := norm_sub_norm_le t z; linarith
  have h2 := hT.mongeAmpere.weak (fun t => NN ε hε (z - t)) ((NN_cd ε hε).comp (contDiff_const.sub contDiff_id)) hc hts
  have h5 : (Δ (vs ε hε u)) z = ∫ t, vv u t * (Δ (NN ε hε)) (z - t) := h1
  rw [h5, ← h2, ← integral_neg, ← integral_indicator discM]
  congr 1; funext t
  by_cases ht : t ∈ Disc
  · rw [vv_in ht, Set.indicator_of_mem ht, lap_refl hN2]; ring
  · rw [vv_out ht, Set.indicator_of_notMem ht, zero_mul]

end
end HE

namespace HE
section
open MeasureTheory Filter Topology Laplacian Metric
open scoped ENNReal Convolution
open OMA.S_arxiv_2510_16412_c2

theorem gen0 {f g : ℝ → ℝ} (h : ∀ x, f x = x * g x) (hg : Continuous g) : HasDerivAt f (g 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have : Tendsto g (𝓝[≠] 0) (𝓝 (g 0)) := hg.continuousAt.continuousWithinAt
  refine this.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  have hx0 : x ≠ 0 := hx
  rw [slope_def_field, h x, h 0]; field_simp; ring

theorem max3 (x : ℝ) : HasDerivAt (fun x : ℝ => max x 0 ^ 3) (3 * max x 0 ^ 2) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have : (fun x : ℝ => max x 0 ^ 3) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h] with y hy; rw [max_eq_right hy.le]; norm_num
    rw [max_eq_right h.le]
    simpa using (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq this
  · subst h
    have := gen0 (f := fun x : ℝ => max x 0 ^ 3) (g := fun x => max x 0 ^ 2) (fun x => by
      rcases le_total x 0 with h | h
      · simp [max_eq_right h]
      · simp [max_eq_left h]; ring) (by fun_prop)
    simpa using this
  · have : (fun x : ℝ => max x 0 ^ 3) =ᶠ[𝓝 x] fun x => x ^ 3 := by
      filter_upwards [lt_mem_nhds h] with y hy; rw [max_eq_left hy.le]
    rw [max_eq_left h.le]
    simpa using (hasDerivAt_pow 3 x).congr_of_eventuallyEq this

theorem max2 (x : ℝ) : HasDerivAt (fun x : ℝ => max x 0 ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with h | h | h
  · have : (fun x : ℝ => max x 0 ^ 2) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [gt_mem_nhds h] with y hy; rw [max_eq_right hy.le]; norm_num
    rw [max_eq_right h.le]
    simpa using (hasDerivAt_const x (0:ℝ)).congr_of_eventuallyEq this
  · subst h
    have := gen0 (f := fun x : ℝ => max x 0 ^ 2) (g := fun x => max x 0) (fun x => by
      rcases le_total x 0 with h | h
      · simp [max_eq_right h]
      · simp [max_eq_left h]; ring) (by fun_prop)
    simpa using this
  · have : (fun x : ℝ => max x 0 ^ 2) =ᶠ[𝓝 x] fun x => x ^ 2 := by
      filter_upwards [lt_mem_nhds h] with y hy; rw [max_eq_left hy.le]
    rw [max_eq_left h.le]
    simpa using (hasDerivAt_pow 2 x).congr_of_eventuallyEq this

noncomputable def q (δ l y : ℝ) : ℝ := max (Real.exp ((y - δ) / l) - 1) 0 ^ 3
noncomputable def q1 (δ l y : ℝ) : ℝ := 3 * max (Real.exp ((y - δ) / l) - 1) 0 ^ 2 * (Real.exp ((y - δ) / l) / l)
noncomputable def q2 (δ l y : ℝ) : ℝ := 6 * max (Real.exp ((y - δ) / l) - 1) 0 * (Real.exp ((y - δ) / l) / l) ^ 2
  + 3 * max (Real.exp ((y - δ) / l) - 1) 0 ^ 2 * (Real.exp ((y - δ) / l) / l / l)

theorem exp_d (δ l y : ℝ) : HasDerivAt (fun y => Real.exp ((y - δ) / l)) (Real.exp ((y - δ) / l) / l) y := by
  have := (((hasDerivAt_id y).sub_const δ).div_const l).exp
  refine this.congr_deriv ?_
  simp; ring

theorem q_d (δ l y : ℝ) : HasDerivAt (q δ l) (q1 δ l y) y :=
  HasDerivAt.comp (h₂ := fun x : ℝ => max x 0 ^ 3) y (max3 (Real.exp ((y - δ) / l) - 1)) ((exp_d δ l y).sub_const 1)

theorem q1_d (δ l y : ℝ) : HasDerivAt (q1 δ l) (q2 δ l y) y := by
  have h1 := HasDerivAt.comp (h₂ := fun x : ℝ => max x 0 ^ 2) y (max2 (Real.exp ((y - δ) / l) - 1)) ((exp_d δ l y).sub_const 1)
  have h2 := (h1.const_mul 3).mul ((exp_d δ l y).div_const l)
  refine h2.congr_deriv ?_
  simp only [q2, Function.comp]; ring

theorem q2_c (δ l : ℝ) : Continuous (q2 δ l) := by unfold q2; fun_prop
theorem q_c (δ l : ℝ) : Continuous (q δ l) := by unfold q; fun_prop
theorem q1_c (δ l : ℝ) : Continuous (q1 δ l) := by unfold q1; fun_prop

theorem exp_small {δ l y : ℝ} (hl : 0 < l) (hy : y ≤ δ) : max (Real.exp ((y - δ) / l) - 1) 0 = 0 := by
  apply max_eq_right
  have : Real.exp ((y - δ) / l) ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hl.le)
  linarith

theorem q_small {δ l y : ℝ} (hl : 0 < l) (hy : y ≤ δ) : q δ l y = 0 := by
  rw [q, exp_small hl hy]; norm_num
theorem q1_small {δ l y : ℝ} (hl : 0 < l) (hy : y ≤ δ) : q1 δ l y = 0 := by
  rw [q1, exp_small hl hy]; norm_num
theorem q2_small {δ l y : ℝ} (hl : 0 < l) (hy : y ≤ δ) : q2 δ l y = 0 := by
  rw [q2, exp_small hl hy]; norm_num
theorem q_nn (δ l y : ℝ) : 0 ≤ q δ l y := by unfold q; positivity
theorem q1_nn {δ l y : ℝ} (hl : 0 < l) : 0 ≤ q1 δ l y := by unfold q1; positivity
theorem q2_nn {δ l y : ℝ} (hl : 0 < l) : 0 ≤ q2 δ l y := by unfold q2; positivity

theorem q1_le {δ l x y : ℝ} (hl : 0 < l) (hδ : 0 ≤ δ) (hy : 0 ≤ x) (hyx : y ≤ x) :
    q1 δ l y ≤ 3 / l * (Real.exp (3 * x / l) - 1) := by
  have h1 : Real.exp ((y - δ) / l) ≤ Real.exp (x / l) := Real.exp_le_exp.2 (by gcongr; linarith)
  have h2 : 1 ≤ Real.exp (x / l) := Real.one_le_exp (by positivity)
  have h3 : Real.exp (3 * x / l) = Real.exp (x / l) ^ 3 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have h4 : max (Real.exp ((y - δ) / l) - 1) 0 ≤ Real.exp (x / l) - 1 := max_le (by linarith) (by linarith)
  rw [h3, q1]
  set E := Real.exp (x / l)
  calc _ ≤ 3 * (E - 1) ^ 2 * (E / l) := by gcongr
    _ = 3 / l * ((E - 1) ^ 2 * E) := by ring
    _ ≤ 3 / l * (E ^ 3 - 1) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      nlinarith

/-- bounded potential -/
noncomputable def PP (ρ : ℝ) (z : ℂ) : ℝ := - Real.arctan (psi ρ z)

theorem PP_cd {ρ : ℝ} (h : 0 < ρ) : ContDiff ℝ 2 (PP ρ) := (Real.contDiff_arctan.comp (psi_cd h)).neg

theorem PP_lap {ρ : ℝ} (h : 0 < ρ) (z : ℂ) : - (Δ (PP ρ)) z =
    2 * (-psi ρ z) / (1 + psi ρ z ^ 2) ^ 2 * (‖z‖ ^ 2 / tt ρ z ^ 2) + 1 / (1 + psi ρ z ^ 2) * (2 * ρ / tt ρ z ^ 2) := by
  have h1 : ∀ x : ℝ, HasDerivAt (fun x => - Real.arctan x) (- (1 + x ^ 2)⁻¹) x := fun x => by
    have := (Real.hasDerivAt_arctan x).fun_neg
    simpa using this
  have h2 : ∀ x : ℝ, HasDerivAt (fun x => - (1 + x ^ 2)⁻¹) (2 * x / (1 + x ^ 2) ^ 2) x := fun x => by
    have h3 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).const_add 1
    refine (h3.fun_inv (by positivity)).neg.congr_deriv ?_
    ring
  have h3 : Continuous fun x : ℝ => 2 * x / (1 + x ^ 2) ^ 2 :=
    (by fun_prop : Continuous fun x : ℝ => 2 * x).div (by fun_prop) fun x => by positivity
  have := chain h1 h2 h3 (psi_cd h) z
  have e : (Δ (PP ρ)) z = (Δ (fun z => - Real.arctan (psi ρ z))) z := rfl
  rw [e, this, psi_grad h, psi_lap h, one_div]; ring

theorem PP_bd {ρ : ℝ} (h : 0 < ρ) {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ PP ρ z ∧ PP ρ z ≤ 2 := by
  have h1 := psi_nonpos h hz
  have h2 := Real.neg_pi_div_two_lt_arctan (psi ρ z)
  have h3 : Real.arctan (psi ρ z) ≤ 0 := by
    have := Real.arctan_strictMono.monotone h1; simpa using this
  have := Real.pi_le_four
  unfold PP; constructor <;> linarith

theorem ext_real (h : ℝ → ℝ) (x M : ℝ) (hM : 0 < M) :
    ext h ((x : EReal).abs / ENNReal.ofReal M) = ENNReal.ofReal (h (|x| / M)) := by
  have e : (x : EReal).abs / ENNReal.ofReal M = ENNReal.ofReal (|x| / M) := by
    rw [EReal.abs_def, ENNReal.ofReal_div_of_pos hM]
  rw [ext, e, if_neg ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity)]

noncomputable def hh (t : ℝ) : ℝ := Real.exp t - 1

theorem core {u : ℂ → ℝ} {ν : Measure ℂ} (hT : IsTest u ν) {M δ s ε ρ : ℝ} (hM : 0 < M) (hδ : 0 < δ)
    (hs : ∀ z, 1 - s < ‖z‖ → vv u z ≤ δ) (hε : 0 < ε) (hεs : 4 * ε ≤ s) (hρ : 0 < ρ)
    (hE : modular hh ν (fun z => (u z : EReal)) M ≤ 1) :
    ∫⁻ z in Disc, ENNReal.ofReal (q δ (48 * M) (vs ε hε u z) * (- (Δ (PP ρ)) z)) ≤
      ENNReal.ofReal (12 * Real.pi / (48 * M)) := by
  set l := 48 * M with hl
  have hl0 : 0 < l := by positivity
  have hpi := Real.pi_pos
  have : IsFiniteMeasure ν := ⟨hT.finite_mass⟩
  set V := vs ε hε u with hV
  have hVcd : ContDiff ℝ 2 V := vs_cd hT ε hε
  have hVsm : ∀ z, δ < V z → ‖z‖ < 1 - s + ε := fun z hz => by
    by_contra h
    have := vs_small hT ε hε hδ hs (not_lt.1 h); linarith
  set G : ℂ → ℝ := fun z => q δ l (V z) with hG
  have hGcd : ContDiff ℝ 2 G := (c2_of (q_d δ l) (q1_d δ l) (q2_c δ l)).comp hVcd
  have hG0 : ∀ z ∉ Disc, G z = 0 := fun z hz => by
    refine q_small hl0 (not_lt.1 fun h => ?_)
    have := hVsm z h; rw [mem_disc] at hz; linarith
  have hGcs : HasCompactSupport G := by
    refine HasCompactSupport.intro (isCompact_closedBall (0:ℂ) 1) fun z hz => hG0 z fun h => hz ?_
    exact ball_subset_closedBall h
  have hPcd := PP_cd hρ
  have hPl := lap_cont hPcd
  have hGl := lap_cont hGcd
  have hPn : ∀ z ∈ Disc, 0 ≤ - (Δ (PP ρ)) z := fun z hz => by
    rw [mem_disc] at hz
    rw [PP_lap hρ]
    have := psi_nonpos hρ hz.le
    have := tt_pos hρ z
    have : 0 ≤ -psi ρ z := by linarith
    positivity
  have hJint : ∀ z, Integrable (fun w => NN ε hε (z - w)) ν := fun z => by
    refine ((NN_cont ε hε).comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport ?_
    exact (NN_cs ε hε).comp_homeomorph (Homeomorph.subLeft z)
  have hJ0 : ∀ z, 0 ≤ ∫ w, NN ε hε (z - w) ∂ν := fun z => integral_nonneg fun w => NN_nonneg ε hε _
  have hpt : ∀ z, - (Δ G) z * PP ρ z ≤ 4 * Real.pi * q1 δ l (V z) * ∫ w, NN ε hε (z - w) ∂ν := by
    intro z
    have hc := chain (q_d δ l) (q1_d δ l) (q2_c δ l) hVcd z
    have hc' : (Δ G) z = _ := hc
    rcases le_or_gt (V z) δ with h | h
    · rw [hc', q1_small hl0 h, q2_small hl0 h]; simp
    · have hz := hVsm z h
      have hlap := vs_lap hT ε hε (z := z) (by linarith)
      rw [hc', ← hV] at *
      rw [hlap]
      obtain ⟨p0, p2⟩ := PP_bd hρ (z := z) (by linarith)
      have a1 := q1_nn (δ := δ) (y := V z) hl0
      have a2 := q2_nn (δ := δ) (y := V z) hl0
      have a3 := hJ0 z
      set J := ∫ w, NN ε hε (z - w) ∂ν
      have a4 : 0 ≤ q2 δ l (V z) * (D 1 V z ^ 2 + D Complex.I V z ^ 2) * PP ρ z := by positivity
      have a5 : 0 ≤ q1 δ l (V z) * J * (2 * Real.pi) * (2 - PP ρ z) := by
        have : 0 ≤ 2 - PP ρ z := by linarith
        positivity
      nlinarith
  have s1 : ∫⁻ z in Disc, ENNReal.ofReal (G z * (- (Δ (PP ρ)) z)) = ENNReal.ofReal (∫ z, - (Δ G) z * PP ρ z) := by
    have hi : Integrable (fun z => G z * (- (Δ (PP ρ)) z)) :=
      (hGcd.continuous.mul hPl.neg).integrable_of_hasCompactSupport hGcs.mul_right
    rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn]
    · congr 1
      rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun z hz => by rw [hG0 z hz, zero_mul])]
      have := ibp hGcd hPcd hGcs
      have e1 : ∀ z, G z * (- (Δ (PP ρ)) z) = - (G z * (Δ (PP ρ)) z) := fun z => by ring
      have e2 : ∀ z, - (Δ G) z * PP ρ z = - ((Δ G) z * PP ρ z) := fun z => by ring
      simp_rw [e1, e2]
      rw [integral_neg, integral_neg, this]
    · filter_upwards [ae_restrict_mem discM] with z hz
      exact mul_nonneg (q_nn _ _ _) (hPn z hz)
  have hΔGcs : HasCompactSupport (Δ G) := by
    have : Δ G = fun z => D 1 (D 1 G) z + D Complex.I (D Complex.I G) z := funext (lap_eq hGcd)
    rw [this]; exact (D_cs (D_cs hGcs _) _).add (D_cs (D_cs hGcs _) _)
  have s2 : ENNReal.ofReal (∫ z, - (Δ G) z * PP ρ z) ≤ ∫⁻ z, ENNReal.ofReal (- (Δ G) z * PP ρ z) := by
    have hi : Integrable (fun z => - (Δ G) z * PP ρ z) := by
      refine (hGl.neg.mul hPcd.continuous).integrable_of_hasCompactSupport ?_
      exact (HasCompactSupport.neg hΔGcs).mul_right
    rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
    refine (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans ENNReal.ofReal_toReal_le
  have s3 : ∫⁻ z, ENNReal.ofReal (- (Δ G) z * PP ρ z) ≤
      ∫⁻ z, ∫⁻ w, ENNReal.ofReal (4 * Real.pi * q1 δ l (V z)) * ENNReal.ofReal (NN ε hε (z - w)) ∂ν := by
    refine lintegral_mono fun z => ?_
    have a1 := q1_nn (δ := δ) (y := V z) hl0
    have hm : Measurable fun w => ENNReal.ofReal (NN ε hε (z - w)) :=
      ((NN_cont ε hε).comp (continuous_const.sub continuous_id)).measurable.ennreal_ofReal
    rw [lintegral_const_mul _ hm, ← ofReal_integral_eq_lintegral_ofReal (hJint z) (Eventually.of_forall fun w => NN_nonneg ε hε _),
      ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (hpt z)
  have hjm : Measurable (Function.uncurry fun (z w : ℂ) => ENNReal.ofReal (4 * Real.pi * q1 δ l (V z)) * ENNReal.ofReal (NN ε hε (z - w))) := by
    have c1 : Continuous fun p : ℂ × ℂ => 4 * Real.pi * q1 δ l (V p.1) :=
      continuous_const.mul ((q1_c δ l).comp (hVcd.continuous.comp continuous_fst))
    have c2 : Continuous fun p : ℂ × ℂ => NN ε hε (p.1 - p.2) := (NN_cont ε hε).comp (continuous_fst.sub continuous_snd)
    exact c1.measurable.ennreal_ofReal.mul c2.measurable.ennreal_ofReal
  have hνD : ∀ᵐ w ∂ν, w ∈ Disc := by
    rw [ae_iff]; exact hT.mongeAmpere.carried
  have s4 : ∫⁻ w, (∫⁻ z, ENNReal.ofReal (4 * Real.pi * q1 δ l (V z)) * ENNReal.ofReal (NN ε hε (z - w))) ∂ν ≤
      ∫⁻ w, ENNReal.ofReal (12 * Real.pi / l) * ENNReal.ofReal (hh (vv u w / M)) ∂ν := by
    refine lintegral_mono fun w => ?_
    have hvw := vv_nonneg hT w
    have hhn : 0 ≤ hh (vv u w / M) := by
      have := Real.one_le_exp (show 0 ≤ vv u w / M by positivity); unfold hh; linarith
    have hone : ∫⁻ z, ENNReal.ofReal (NN ε hε (z - w)) = 1 := by
      rw [lintegral_sub_right_eq_self (fun z => ENNReal.ofReal (NN ε hε z)) w,
        ← ofReal_integral_eq_lintegral_ofReal (NN_int ε hε) (Eventually.of_forall fun w => NN_nonneg ε hε _), NN_one]
      simp
    calc _ ≤ ∫⁻ z, (ENNReal.ofReal (12 * Real.pi / l) * ENNReal.ofReal (hh (vv u w / M))) * ENNReal.ofReal (NN ε hε (z - w)) := by
          refine lintegral_mono fun z => ?_
          by_cases hzw : ‖z - w‖ < ε
          · refine mul_le_mul' ?_ le_rfl
            rw [← ENNReal.ofReal_mul (by positivity)]
            refine ENNReal.ofReal_le_ofReal ?_
            rcases le_or_gt (V z) δ with h | h
            · rw [q1_small hl0 h, mul_zero]; positivity
            · have hz := hVsm z h
              have hball : closedBall w (2 * ε) ⊆ Disc := fun t ht => by
                rw [mem_closedBall, dist_eq_norm] at ht
                rw [mem_disc]
                have h1 := norm_sub_norm_le t w
                have h2 := norm_sub_norm_le w z
                rw [norm_sub_rev] at h2; linarith
              have h3 := vs_le hT ε hε hball hzw
              have h4 := q1_le (δ := δ) hl0 hδ.le (show 0 ≤ 16 * vv u w by positivity) h3
              have e5 : 3 * (16 * vv u w) / l = vv u w / M := by rw [hl]; field_simp; ring
              rw [e5] at h4
              calc _ ≤ 4 * Real.pi * (3 / l * (Real.exp (vv u w / M) - 1)) := by gcongr
                _ = _ := by unfold hh; ring
          · rw [NN_zero ε hε (not_lt.1 hzw)]; simp
      _ = _ := by
          have hm : Measurable fun z => ENNReal.ofReal (NN ε hε (z - w)) :=
            ((NN_cont ε hε).comp (continuous_id.sub continuous_const)).measurable.ennreal_ofReal
          rw [lintegral_const_mul _ hm, hone, mul_one]
  have s5 : ∫⁻ w, ENNReal.ofReal (hh (vv u w / M)) ∂ν ≤ 1 := by
    refine le_trans (le_of_eq ?_) hE
    rw [modular, ← Measure.restrict_eq_self_of_ae_mem hνD, Measure.restrict_restrict discM, Set.inter_self]
    refine setLIntegral_congr_fun discM fun w hw => ?_
    rw [ext_real _ _ _ hM, vv_in hw, abs_of_nonpos (hT.nonpos w hw)]
  calc _ = _ := s1
    _ ≤ _ := s2
    _ ≤ _ := s3
    _ = _ := lintegral_lintegral_swap hjm.aemeasurable
    _ ≤ _ := s4
    _ = ENNReal.ofReal (12 * Real.pi / l) * ∫⁻ w, ENNReal.ofReal (hh (vv u w / M)) ∂ν := by
        refine lintegral_const_mul _ ?_
        have := vv_meas hT
        unfold hh; fun_prop
    _ ≤ _ := by
        calc _ ≤ ENNReal.ofReal (12 * Real.pi / l) * 1 := mul_le_mul' le_rfl s5
          _ = _ := mul_one _

end
end HE

namespace HE
section
open MeasureTheory Filter Topology Laplacian Metric
open scoped ENNReal Convolution
open OMA.S_arxiv_2510_16412_c2

theorem bdry {u : ℂ → ℝ} {ν : Measure ℂ} (hT : IsTest u ν) {δ : ℝ} (hδ : 0 < δ) :
    ∃ s : ℝ, 0 < s ∧ ∀ z, 1 - s < ‖z‖ → vv u z ≤ δ := by
  have h1 : ∀ ζ ∈ sphere (0:ℂ) 1, {z | vv u z < δ} ∈ 𝓝 ζ := by
    intro ζ hζ
    have hζ' : ‖ζ‖ = 1 := by simpa using hζ
    have h2 := (hT.boundary ζ hζ').eventually (lt_mem_nhds (show -δ < 0 by linarith))
    rw [eventually_nhdsWithin_iff] at h2
    filter_upwards [h2] with z hz
    by_cases hzd : z ∈ Disc
    · have := hz hzd; simp only [Set.mem_setOf_eq, vv_in hzd]; linarith
    · simp only [Set.mem_setOf_eq, vv_out hzd]; exact hδ
  have h3 : sphere (0:ℂ) 1 ⊆ interior {z | vv u z < δ} := fun ζ hζ => mem_interior_iff_mem_nhds.2 (h1 ζ hζ)
  obtain ⟨s, hs, h4⟩ := (isCompact_sphere (0:ℂ) 1).exists_thickening_subset_open isOpen_interior h3
  refine ⟨min s 1, by positivity, fun z hz => ?_⟩
  by_cases hzd : z ∈ Disc
  · rw [mem_disc] at hzd
    have hz0 : 0 < ‖z‖ := by have := min_le_right s 1; linarith
    have h5 : z ∈ thickening s (sphere (0:ℂ) 1) := by
      rw [mem_thickening_iff]
      refine ⟨(‖z‖⁻¹ : ℝ) • z, by simp [norm_smul, hz0.ne'], ?_⟩
      have e : z - (‖z‖⁻¹ : ℝ) • z = (1 - ‖z‖⁻¹ : ℝ) • z := by rw [sub_smul, one_smul]
      have h6 : 1 ≤ ‖z‖⁻¹ := (one_le_inv₀ hz0).2 hzd.le
      rw [dist_eq_norm, e, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      have e2 : -(1 - ‖z‖⁻¹) * ‖z‖ = 1 - ‖z‖ := by field_simp; ring
      rw [e2]; have := min_le_left s 1; linarith
    exact (interior_subset (h4 h5)).le
  · rw [vv_out hzd]; exact hδ.le

noncomputable def AA (ρ : ℝ) (z : ℂ) : ℝ := 2 * (-psi ρ z) / (1 + psi ρ z ^ 2) ^ 2 * (‖z‖ ^ 2 / tt ρ z ^ 2)

theorem AA_le {ρ : ℝ} (h : 0 < ρ) (z : ℂ) : AA ρ z ≤ - (Δ (PP ρ)) z := by
  rw [PP_lap h, AA]
  have := tt_pos h z
  have : 0 ≤ 1 / (1 + psi ρ z ^ 2) * (2 * ρ / tt ρ z ^ 2) := by positivity
  linarith

theorem AA_cont {ρ : ℝ} (h : 0 < ρ) : Continuous (AA ρ) := by
  have c1 : Continuous (psi ρ) := (psi_cd h (n := 0)).continuous
  have c2 : Continuous (tt ρ) := (tt_cd ρ (n := 0)).continuous
  unfold AA
  refine Continuous.mul (Continuous.div (by fun_prop) (by fun_prop) fun z => by positivity) (Continuous.div (by fun_prop) (by fun_prop) fun z => ?_)
  have := tt_pos h z; positivity

theorem AA_lim {z : ℂ} (hz : z ≠ 0) : Tendsto (fun ρ : ℝ => AA ρ z) (𝓝 0) (𝓝 (dens z)) := by
  have hn : 0 < ‖z‖ := norm_pos_iff.2 hz
  have c1 : ContinuousAt (fun ρ : ℝ => tt ρ z) 0 := by unfold tt; fun_prop
  have v1 : tt 0 z = ‖z‖ ^ 2 := by rw [tt_eq, add_zero]
  have v2 : psi 0 z = Real.log ‖z‖ := by rw [psi, v1, Real.log_pow]; simp
  have c2 : ContinuousAt (fun ρ : ℝ => psi ρ z) 0 := by
    unfold psi
    refine ((c1.log (by rw [v1]; positivity)).const_mul _).sub (ContinuousAt.const_mul (ContinuousAt.log (by fun_prop) (by norm_num)) _)
  have c3 : ContinuousAt (fun ρ : ℝ => AA ρ z) 0 := by
    unfold AA
    refine ContinuousAt.mul (ContinuousAt.div (by fun_prop) (by fun_prop) (by positivity)) (ContinuousAt.div (by fun_prop) (by fun_prop) ?_)
    rw [v1]; positivity
  have e : AA 0 z = dens z := by
    rw [AA, v1, v2, dens]; field_simp
  rw [← e]; exact c3

theorem trud3 {u : ℂ → ℝ} {ν : Measure ℂ} (hT : IsTest u ν) {M : ℝ} (hM : 0 < M)
    (hE : modular hh ν (fun z => (u z : EReal)) M ≤ 1) :
    ∫⁻ z in Disc, ENNReal.ofReal (hh (vv u z / (48 * M)) ^ 3 * dens z) ≤ ENNReal.ofReal (12 * Real.pi / (48 * M)) := by
  set l := 48 * M with hl
  have hl0 : 0 < l := by positivity
  have hd0 : ∀ n : ℕ, 0 < 1 / ((n:ℝ) + 1) := fun n => by positivity
  choose S hS0 hS using fun n : ℕ => bdry hT (hd0 n)
  set e : ℕ → ℝ := fun n => min (S n / 4) (1 / ((n:ℝ) + 1)) with he
  have he0 : ∀ n, 0 < e n := fun n => lt_min (by have := hS0 n; positivity) (hd0 n)
  have heS : ∀ n, 4 * e n ≤ S n := fun n => by have := min_le_left (S n / 4) (1 / ((n:ℝ) + 1)); simp only [he]; linarith
  have hlim1 : Tendsto (fun n : ℕ => 1 / ((n:ℝ) + 1)) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have helim : Tendsto e atTop (𝓝 0) :=
    squeeze_zero (fun n => (he0 n).le) (fun n => min_le_right _ _) hlim1
  set H : ℕ → ℂ → ℝ≥0∞ := fun n z => ENNReal.ofReal (q (1 / ((n:ℝ) + 1)) l (vs (e n) (he0 n) u z) * AA (1 / ((n:ℝ) + 1)) z) with hH
  have hHle : ∀ n, ∫⁻ z in Disc, H n z ≤ ENNReal.ofReal (12 * Real.pi / l) := fun n => by
    refine le_trans (lintegral_mono fun z => ENNReal.ofReal_le_ofReal ?_)
      (core hT hM (hd0 n) (hS n) (he0 n) (heS n) (hd0 n) hE)
    exact mul_le_mul_of_nonneg_left (AA_le (hd0 n) z) (q_nn _ _ _)
  have hHm : ∀ n, Measurable (H n) := fun n =>
    (((q_c _ _).comp (vs_cd hT _ _).continuous).mul (AA_cont (hd0 n))).measurable.ennreal_ofReal
  have hleb := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (μ := (volume : Measure ℂ))
    (φ := fun n => bmp (e n) (he0 n)) (l := atTop) (K := 2) (g := vv u) helim
    (Eventually.of_forall fun n => by simp only [bmp]; linarith) (vv_int hT).locallyIntegrable
  have hne : ∀ᵐ z : ℂ, z ≠ 0 := by simp [ae_iff]
  have hlim : ∀ᵐ z ∂(volume.restrict Disc), liminf (fun n => H n z) atTop = ENNReal.ofReal (hh (vv u z / l) ^ 3 * dens z) := by
    filter_upwards [ae_restrict_of_ae hleb, ae_restrict_of_ae hne] with z h1 h2
    refine Tendsto.liminf_eq ?_
    refine (ENNReal.continuous_ofReal.tendsto _).comp (Tendsto.mul ?_ ((AA_lim h2).comp hlim1))
    have h3 : Tendsto (fun n => vs (e n) (he0 n) u z) atTop (𝓝 (vv u z)) := by
      refine h1.congr fun n => ?_
      rw [convolution_lsmul_swap, vs_eq]
      congr 1; funext t
      rw [smul_eq_mul, mul_comm]; rfl
    have h4 : Continuous fun p : ℝ × ℝ => q p.1 l p.2 := by unfold q; fun_prop
    have h5 := (h4.tendsto (0, vv u z)).comp (hlim1.prodMk_nhds h3)
    have e6 : q 0 l (vv u z) = hh (vv u z / l) ^ 3 := by
      have := Real.one_le_exp (show 0 ≤ vv u z / l from div_nonneg (vv_nonneg hT z) hl0.le)
      rw [q, hh, sub_zero, max_eq_left (by linarith)]
    rw [← e6]; exact h5
  rw [← lintegral_congr_ae hlim]
  refine (lintegral_liminf_le hHm).trans ?_
  exact liminf_le_of_le (by isBoundedDefault) fun b hb => by
    obtain ⟨n, hn⟩ := hb.exists
    exact hn.trans (hHle n)

noncomputable def mu : Measure ℂ := (volume.restrict Disc).withDensity (fun z => ENNReal.ofReal (dens z))

theorem mu_restrict : mu.restrict Disc = mu := by
  rw [mu, restrict_withDensity discM, Measure.restrict_restrict discM, Set.inter_self]

theorem mu_lint {f : ℂ → ℝ≥0∞} (hf : AEMeasurable f (volume.restrict Disc)) :
    ∫⁻ z in Disc, f z ∂mu = ∫⁻ z in Disc, ENNReal.ofReal (dens z) * f z := by
  rw [mu_restrict, mu, lintegral_withDensity_eq_lintegral_mul₀ dens_meas.ennreal_ofReal.aemeasurable hf]; rfl

theorem mu_fin : ∫⁻ z in Disc, ENNReal.ofReal (dens z) < ⊤ := by
  have h := dens_int (a := 0) (by norm_num)
  simp only [Real.rpow_zero, one_mul] at h
  exact h.lintegral_lt_top

theorem mu_univ : mu Set.univ < ⊤ := by
  rw [mu, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact mu_fin

theorem hh_mono : Monotone hh := fun a b h => by unfold hh; have := Real.exp_le_exp.2 h; linarith
theorem hh_nn {t : ℝ} (h : 0 ≤ t) : 0 ≤ hh t := by unfold hh; have := Real.one_le_exp h; linarith

theorem ext_mono : Monotone (ext hh) := by
  intro x y hxy
  by_cases hy : y = ⊤
  · rw [hy]; simp [ext]
  · have hx : x ≠ ⊤ := ne_top_of_le_ne_top hy hxy
    rw [ext, ext, if_neg hx, if_neg hy]
    exact ENNReal.ofReal_le_ofReal (hh_mono (ENNReal.toReal_mono hy hxy))

theorem ext_ge (x : ℝ≥0∞) : x ≤ ext hh x := by
  by_cases hx : x = ⊤
  · rw [hx]; simp [ext]
  · rw [ext, if_neg hx]
    conv_lhs => rw [← ENNReal.ofReal_toReal hx]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold hh; have := Real.add_one_le_exp x.toReal; linarith

theorem ext_cont : Continuous (ext hh) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = ⊤
  · subst hx
    have : ext hh ⊤ = ⊤ := by simp [ext]
    unfold ContinuousAt; rw [this]
    exact tendsto_nhds_top_mono' tendsto_id ext_ge
  · have h1 : (fun y => ENNReal.ofReal (hh y.toReal)) =ᶠ[𝓝 x] ext hh := by
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      have hy' : y ≠ ⊤ := hy
      rw [ext, if_neg hy']
    refine ContinuousAt.congr ?_ h1
    have h2 : Continuous hh := by unfold hh; fun_prop
    exact ENNReal.continuous_ofReal.continuousAt.comp (h2.continuousAt.comp (ENNReal.continuousAt_toReal hx))

theorem modular_anti (μ : Measure ℂ) (f : ℂ → EReal) {l l' : ℝ} (h : l ≤ l') :
    modular hh μ f l' ≤ modular hh μ f l :=
  lintegral_mono fun z => ext_mono (ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal h) _)

theorem abs_lim {x : ℕ → ℝ} {y : EReal} (h : Tendsto (fun j => (x j : EReal)) atTop (𝓝 y)) (hx : ∀ j, x j ≤ 0) :
    Tendsto (fun j => (x j : EReal).abs) atTop (𝓝 y.abs) := by
  induction y using EReal.rec with
  | bot =>
    have e : (⊥ : EReal).abs = ⊤ := rfl
    rw [e, ENNReal.tendsto_nhds_top_iff_nnreal]
    intro r
    filter_upwards [(EReal.tendsto_nhds_bot_iff_real.1 h) (-(r:ℝ) - 1)] with j hj
    have hj' : x j < -(r:ℝ) - 1 := by exact_mod_cast hj
    rw [EReal.abs_def, ENNReal.coe_nnreal_eq]
    have := neg_abs_le (x j)
    exact (ENNReal.ofReal_lt_ofReal_iff (by have := r.coe_nonneg; linarith)).2 (by linarith)
  | top =>
    exfalso
    have := (EReal.tendsto_nhds_top_iff_real.1 h 0).exists
    obtain ⟨j, hj⟩ := this
    have : (0:ℝ) < x j := by exact_mod_cast hj
    linarith [hx j]
  | coe y =>
    have h1 : Tendsto x atTop (𝓝 y) := EReal.tendsto_coe.1 h
    simp_rw [EReal.abs_def]
    exact (ENNReal.continuous_ofReal.tendsto _).comp h1.abs

theorem trud {u : ℂ → ℝ} {ν : Measure ℂ} (hT : IsTest u ν) {M : ℝ} (hM : 0 < M)
    (hE : modular hh ν (fun z => (u z : EReal)) M ≤ 1) :
    modular hh mu (fun z => (u z : EReal)) (48 * M) ≤
      (∫⁻ z in Disc, ENNReal.ofReal (dens z)) + ENNReal.ofReal (12 * Real.pi / (48 * M)) := by
  have hm := vv_meas hT
  have hhm : Measurable hh := by unfold hh; fun_prop
  have e1 : modular hh mu (fun z => (u z : EReal)) (48 * M) = ∫⁻ z in Disc, ENNReal.ofReal (hh (vv u z / (48 * M))) ∂mu := by
    refine setLIntegral_congr_fun discM fun w hw => ?_
    rw [ext_real _ _ _ (by positivity), vv_in hw, abs_of_nonpos (hT.nonpos w hw)]
  rw [e1, mu_lint (by fun_prop)]
  refine le_trans ?_ (add_le_add le_rfl (trud3 hT hM hE))
  rw [← lintegral_add_left dens_meas.ennreal_ofReal]
  refine setLIntegral_mono' discM fun z hz => ?_
  have hd := dens_nonneg hz
  have hx := hh_nn (show 0 ≤ vv u z / (48 * M) from div_nonneg (vv_nonneg hT z) (by positivity))
  rw [← ENNReal.ofReal_mul hd, ← ENNReal.ofReal_add hd (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set x := hh (vv u z / (48 * M))
  have : x ≤ 1 + x ^ 3 := by nlinarith [sq_nonneg (x - 1), mul_nonneg hx (sq_nonneg (x - 1))]
  nlinarith

theorem inclusion (φ : ℂ → EReal) (hφ : φ ∈ EnergyClass hh) : MemOrlicz hh mu φ := by
  obtain ⟨-, u, ν, hT, -, hlim, hsup⟩ := hφ
  obtain ⟨M, -, hlt, -⟩ := ENNReal.lt_iff_exists_real_btwn.1 hsup
  have hMpos : 0 < M := by
    by_contra h
    rw [ENNReal.ofReal_of_nonpos (not_lt.1 h)] at hlt; exact not_lt_bot hlt
  have hmod : ∀ j, modular hh (ν j) (fun z => (u j z : EReal)) M ≤ 1 := by
    intro j
    have h1 : luxNorm hh (ν j) (fun z => (u j z : EReal)) < ENNReal.ofReal M := lt_of_le_of_lt (le_iSup (fun j => luxNorm hh (ν j) (fun z => (u j z : EReal))) j) hlt
    simp only [luxNorm, iInf_lt_iff] at h1
    obtain ⟨l, hl0, hl1, hl2⟩ := h1
    exact (modular_anti _ _ ((ENNReal.ofReal_lt_ofReal_iff hMpos).1 hl2).le).trans hl1
  have hme : ∀ j, AEMeasurable (fun z => (u j z : EReal)) (mu.restrict Disc) := fun j => by
    have h1 : AEMeasurable (fun z => ((- vv (u j) z : ℝ) : EReal)) (mu.restrict Disc) :=
      (vv_meas (hT j)).neg.coe_real_ereal.aemeasurable
    refine h1.congr ?_
    filter_upwards [ae_restrict_mem discM] with z hz
    rw [vv_in hz, neg_neg]
  refine ⟨aemeasurable_of_tendsto_metrizable_ae atTop hme ?_, 48 * M, by positivity, ?_⟩
  · filter_upwards [ae_restrict_mem discM] with z hz using hlim z hz
  · set C := (∫⁻ z in Disc, ENNReal.ofReal (dens z)) + ENNReal.ofReal (12 * Real.pi / (48 * M)) with hC
    have hCt : C < ⊤ := ENNReal.add_lt_top.2 ⟨mu_fin, ENNReal.ofReal_lt_top⟩
    refine lt_of_le_of_lt ?_ hCt
    have hF : ∀ᵐ z ∂(mu.restrict Disc), liminf (fun j => ext hh ((u j z : EReal).abs / ENNReal.ofReal (48 * M))) atTop =
        ext hh ((φ z).abs / ENNReal.ofReal (48 * M)) := by
      filter_upwards [ae_restrict_mem discM] with z hz
      refine Tendsto.liminf_eq ((ext_cont.tendsto _).comp ?_)
      refine ENNReal.Tendsto.div_const (abs_lim (hlim z hz) fun j => (hT j).nonpos z hz) (Or.inr ?_)
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne'
    rw [modular, ← lintegral_congr_ae hF]
    refine (lintegral_liminf_le' fun j => ?_).trans ?_
    · have h2 : AEMeasurable (fun z => ENNReal.ofReal (hh (vv (u j) z / (48 * M)))) (mu.restrict Disc) := by
        have := vv_meas (hT j)
        unfold hh; fun_prop
      refine h2.congr ?_
      filter_upwards [ae_restrict_mem discM] with w hw
      rw [ext_real _ _ _ (by positivity), vv_in hw, abs_of_nonpos ((hT j).nonpos w hw)]
    · exact liminf_le_of_le (by isBoundedDefault) fun b hb => by
        obtain ⟨n, hn⟩ := hb.exists
        exact hn.trans (trud (hT n) hMpos (hmod n))

end
end HE

namespace HE
section
open MeasureTheory Filter Topology Laplacian Metric
open scoped ENNReal Convolution
open OMA.S_arxiv_2510_16412_c2

theorem hh_weight : IsWeight hh := by
  refine ⟨?_, ?_, by simp [hh], ?_, ?_⟩
  · have := (convexOn_exp.subset (Set.subset_univ (Set.Ici (0:ℝ))) (convex_Ici 0)).add_const (-1)
    exact this
  · intro a _ b _ h; have := Real.exp_lt_exp.2 h; unfold hh; linarith
  · have := (Real.hasDerivAt_exp 0).sub_const 1
    rw [Real.exp_zero] at this
    exact this.hasDerivWithinAt
  · have h1 := Real.tendsto_exp_div_pow_atTop 1
    have h2 : Tendsto (fun s : ℝ => Real.exp s / s ^ 1 + (-1)) atTop atTop := tendsto_atTop_add_const_right _ _ h1
    refine tendsto_atTop_mono' _ ?_ h2
    filter_upwards [eventually_ge_atTop 1] with s hs
    have hs0 : 0 < s := by linarith
    unfold hh
    rw [pow_one, sub_div]
    have : 1 / s ≤ 1 := by rw [div_le_one hs0]; exact hs
    linarith

theorem psi_abs {ρ : ℝ} (h : 0 < ρ) {z : ℂ} (hz : z ∈ Disc) : |psi ρ z| = - psi ρ z :=
  abs_of_nonpos (psi_nonpos h (mem_disc.1 hz).le)

theorem psi_energy {ρ : ℝ} (h : 0 < ρ) : luxNorm hh (psiMA ρ) (fun z => (psi ρ z : EReal)) < ⊤ := by
  have hT := psi_test h
  set m := (psiMA ρ Set.univ).toReal with hm
  set B := 2⁻¹ * Real.log ((1 + ρ) / ρ) with hB
  have h1 : Tendsto (fun l : ℝ => hh (B / l) * m) atTop (𝓝 (hh 0 * m)) := by
    have hc : Continuous hh := by unfold hh; fun_prop
    exact ((hc.tendsto 0).comp (tendsto_const_nhds.div_atTop tendsto_id)).mul_const m
  have h2 : hh 0 * m < 1 := by simp [hh]
  obtain ⟨l, hl1, hl0⟩ := ((h1.eventually (gt_mem_nhds h2)).and (eventually_gt_atTop 0)).exists
  have h3 : modular hh (psiMA ρ) (fun z => (psi ρ z : EReal)) l ≤ 1 := by
    have hBz : 0 ≤ B / l := by
      have := psi_le_R h 0
      have h0 := psi_nonpos h (z := 0) (by simp)
      have : 0 ≤ B := by linarith
      positivity
    calc _ ≤ ∫⁻ z in Disc, ENNReal.ofReal (hh (B / l)) ∂(psiMA ρ) := by
          refine setLIntegral_mono' disc_meas fun z hz => ?_
          rw [ext_real _ _ _ hl0, psi_abs h hz]
          refine ENNReal.ofReal_le_ofReal (hh_mono ?_)
          exact div_le_div_of_nonneg_right (psi_le_R h z) hl0.le
      _ ≤ ENNReal.ofReal (hh (B / l)) * psiMA ρ Set.univ := by
          rw [setLIntegral_const]; exact mul_le_mul' le_rfl (measure_mono (Set.subset_univ _))
      _ = ENNReal.ofReal (hh (B / l) * m) := by
          rw [ENNReal.ofReal_mul (hh_nn hBz), hm, ENNReal.ofReal_toReal hT.finite_mass.ne]
      _ ≤ 1 := by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hl1.le
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := l))
  exact iInf_le_of_le l (iInf_le_of_le hl0 (iInf_le_of_le h3 le_rfl))

theorem psi_mem {ρ : ℝ} (h : 0 < ρ) : (fun z => (psi ρ z : EReal)) ∈ EnergyClass hh := by
  refine ⟨⟨0, by simp [Disc], EReal.coe_ne_bot _⟩, fun _ => psi ρ, fun _ => psiMA ρ, fun _ => psi_test h,
    fun z _ => antitone_const, fun z _ => tendsto_const_nhds, ?_⟩
  rw [ciSup_const]; exact psi_energy h

theorem psi_ne {ρ : ℝ} (h : 0 < ρ) : ∃ z ∈ Disc, (psi ρ z : EReal) ≠ 0 := by
  refine ⟨0, by simp [Disc], ?_⟩
  have h1 : psi ρ 0 < 0 := by
    have : tt ρ 0 = ρ := by simp [tt]
    rw [psi, this]
    have := Real.log_lt_log h (show ρ < 1 + ρ by linarith)
    linarith
  exact_mod_cast h1.ne

theorem modular_half (f : ℂ → EReal) (l : ℝ) :
    modular hh ((2 : ℝ≥0∞)⁻¹ • mu) f l = 2⁻¹ * modular hh mu f l := by
  rw [modular, Measure.restrict_smul, lintegral_smul_measure]; rfl

theorem kappa_le : kappa hh mu ≤ 1 := by
  refine iSup_le fun φ => iSup_le fun _ => iSup_le fun _ => ?_
  refine ENNReal.div_le_of_le_mul ?_
  rw [one_mul]
  refine le_iInf fun l => le_iInf fun hl => le_iInf fun h => ?_
  refine iInf_le_of_le l (iInf_le_of_le hl (iInf_le_of_le ?_ le_rfl))
  rw [modular_half]
  calc _ ≤ 1 * modular hh mu φ l := mul_le_mul' (by simp) le_rfl
    _ ≤ 1 := by rw [one_mul]; exact h

/-- quotient bound from two scales -/
theorem kappa_ge {ρ s s' : ℝ} (h : 0 < ρ) (hs : 0 < s) (hs' : 0 < s')
    (h1 : modular hh mu (fun z => (psi ρ z : EReal)) (1 / s) ≤ 1)
    (h2 : 2 < modular hh mu (fun z => (psi ρ z : EReal)) (1 / s')) : ENNReal.ofReal (s / s') ≤ kappa hh mu := by
  refine le_trans ?_ (le_iSup_of_le (fun z => (psi ρ z : EReal)) (le_iSup_of_le (psi_mem h) (le_iSup_of_le (psi_ne h) le_rfl)))
  have a1 : luxNorm hh mu (fun z => (psi ρ z : EReal)) ≤ ENNReal.ofReal (1 / s) :=
    iInf_le_of_le _ (iInf_le_of_le (by positivity) (iInf_le_of_le h1 le_rfl))
  have a2 : ENNReal.ofReal (1 / s') ≤ luxNorm hh ((2 : ℝ≥0∞)⁻¹ • mu) (fun z => (psi ρ z : EReal)) := by
    refine le_iInf fun l => le_iInf fun hl => le_iInf fun h3 => ENNReal.ofReal_le_ofReal ?_
    by_contra hlt
    have h4 := modular_anti mu (fun z => (psi ρ z : EReal)) (not_le.1 hlt).le
    have h5 := h2.trans_le h4
    rw [modular_half] at h3
    have h6 : (2:ℝ≥0∞) * (2⁻¹ * modular hh mu (fun z => (psi ρ z : EReal)) l) ≤ 2 * 1 := mul_le_mul' le_rfl h3
    rw [← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul, mul_one] at h6
    exact absurd h5 (not_lt.2 h6)
  have e : s / s' = (1 / s') / (1 / s) := by field_simp
  rw [e, ENNReal.ofReal_div_of_pos (by positivity)]
  exact ENNReal.div_le_div a2 a1

noncomputable def rr (n : ℕ) : ℝ := 1 / ((n:ℝ) + 1)
noncomputable def RR (n : ℕ) : ℝ := 2⁻¹ * Real.log ((n:ℝ) + 2)

theorem rr_pos (n : ℕ) : 0 < rr n := by unfold rr; positivity
theorem RR_eq (n : ℕ) : 2⁻¹ * Real.log ((1 + rr n) / rr n) = RR n := by
  have : (1 + rr n) / rr n = (n:ℝ) + 2 := by unfold rr; field_simp; ring
  rw [this, RR]
theorem RR_lim : Tendsto RR atTop atTop := by
  have : Tendsto (fun n : ℕ => (n:ℝ) + 2) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
  exact (Real.tendsto_log_atTop.comp this).const_mul_atTop (by norm_num)
theorem RR_pos (n : ℕ) : 0 < RR n := by
  have : 0 < Real.log ((n:ℝ) + 2) := Real.log_pos (by have : (0:ℝ) ≤ n := n.cast_nonneg; linarith)
  unfold RR; positivity

theorem conc {w R : ℝ} (hw : 0 ≤ w) (hwR : w ≤ R) (hR : 0 < R) : w * (Real.log (1 + R) / R) ≤ Real.log (1 + w) := by
  have hx1 : (1:ℝ) ∈ Set.Ioi (0:ℝ) := Set.mem_Ioi.2 one_pos
  have hx2 : (1 + R) ∈ Set.Ioi (0:ℝ) := Set.mem_Ioi.2 (by linarith)
  have ha1 : 0 ≤ 1 - w / R := by rw [sub_nonneg, div_le_one hR]; exact hwR
  have hb1 : 0 ≤ w / R := by positivity
  have hab1 : (1 - w / R) + w / R = 1 := by ring
  have h := strictConcaveOn_log_Ioi.concaveOn.2 hx1 hx2 ha1 hb1 hab1
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at h
  have e : (1 - w / R) * 1 + w / R * (1 + R) = 1 + w := by field_simp; ring
  rw [e] at h
  calc _ = w / R * Real.log (1 + R) := by ring
    _ ≤ _ := h

theorem sc_lim : Tendsto (fun n => Real.log (1 + RR n) / RR n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => Real.log (1 + x) / x) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by
      have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
      simpa using this
    have h3 : Tendsto (fun x : ℝ => 1 + x) atTop atTop := tendsto_atTop_add_const_left _ _ tendsto_id
    have h4 := (h2.comp h3).const_mul 2
    rw [mul_zero] at h4
    refine squeeze_zero' ?_ ?_ h4
    · filter_upwards [eventually_ge_atTop 1] with x hx
      exact div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    · filter_upwards [eventually_ge_atTop 1] with x hx
      have hl : 0 ≤ Real.log (1 + x) := Real.log_nonneg (by linarith)
      simp only [Function.comp]
      rw [← mul_div_assoc, div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
  exact h1.comp RR_lim

theorem upper {a : ℝ} (ha0 : 0 < a) (ha : a < 2) :
    ∀ᶠ n in atTop, modular hh mu (fun z => (psi (rr n) z : EReal)) (1 / (a * (Real.log (1 + RR n) / RR n))) ≤ 1 := by
  set s : ℕ → ℝ := fun n => a * (Real.log (1 + RR n) / RR n) with hs
  have hs0 : ∀ n, 0 < s n := fun n => by
    have h1 := RR_pos n
    have h2 : 0 < Real.log (1 + RR n) := Real.log_pos (by linarith)
    simp only [hs]; positivity
  have hsl : Tendsto s atTop (𝓝 0) := by have := sc_lim.const_mul a; rwa [mul_zero] at this
  have hc : Continuous hh := by unfold hh; fun_prop
  have e1 : ∀ n, modular hh mu (fun z => (psi (rr n) z : EReal)) (1 / s n) =
      ∫⁻ z in Disc, ENNReal.ofReal (dens z * hh (|psi (rr n) z| * s n)) := by
    intro n
    have hcp : Continuous (psi (rr n)) := (psi_cd (rr_pos n) (n := 0)).continuous
    have : modular hh mu (fun z => (psi (rr n) z : EReal)) (1 / s n) =
        ∫⁻ z in Disc, ENNReal.ofReal (hh (|psi (rr n) z| * s n)) ∂mu := by
      refine lintegral_congr fun z => ?_
      rw [ext_real _ _ _ (by have := hs0 n; positivity)]; congr 2; simp
    have hcc : Continuous fun z => hh (|psi (rr n) z| * s n) := hc.comp (hcp.abs.mul continuous_const)
    rw [this, mu_lint hcc.measurable.ennreal_ofReal.aemeasurable]
    refine setLIntegral_congr_fun discM fun z hz => ?_
    rw [← ENNReal.ofReal_mul (dens_nonneg hz)]
  have hne : ∀ᵐ z : ℂ, z ≠ 0 := by simp [ae_iff]
  have hlim : Tendsto (fun n => ∫⁻ z in Disc, ENNReal.ofReal (dens z * hh (|psi (rr n) z| * s n))) atTop
      (𝓝 (∫⁻ z in Disc, 0)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun z => ENNReal.ofReal ((1 - Real.log ‖z‖) ^ a * dens z)) ?_ ?_ ?_ ?_
    · intro n
      have hcp : Continuous (psi (rr n)) := (psi_cd (rr_pos n) (n := 0)).continuous
      exact (dens_meas.mul (hc.comp (hcp.abs.mul continuous_const)).measurable).ennreal_ofReal
    · intro n
      filter_upwards [ae_restrict_mem discM, ae_restrict_of_ae hne] with z hz hz0
      refine ENNReal.ofReal_le_ofReal ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (dens_nonneg hz)
      have hz1 := (mem_disc.1 hz).le
      rw [psi_abs (rr_pos n) hz]
      set w := - psi (rr n) z with hw
      have hw0 : 0 ≤ w := by have := psi_nonpos (rr_pos n) hz1; linarith
      have hwR : w ≤ RR n := by rw [← RR_eq]; exact psi_le_R (rr_pos n) z
      have hwL : w ≤ - Real.log ‖z‖ := psi_le_L (rr_pos n) hz1 hz0
      have h1 := conc hw0 hwR (RR_pos n)
      have h2 : w * s n ≤ Real.log (1 + w) * a := by simp only [hs]; nlinarith
      have h3 : Real.exp (w * s n) ≤ (1 + w) ^ a := by
        rw [Real.rpow_def_of_pos (by linarith)]; exact Real.exp_le_exp.2 h2
      have h4 : (1 + w) ^ a ≤ (1 - Real.log ‖z‖) ^ a := Real.rpow_le_rpow (by linarith) (by linarith) ha0.le
      unfold hh; linarith
    · exact (dens_int ha).lintegral_lt_top.ne
    · filter_upwards [ae_restrict_mem discM, ae_restrict_of_ae hne] with z hz hz0
      have hz1 := (mem_disc.1 hz).le
      have h1 : Tendsto (fun n => |psi (rr n) z| * s n) atTop (𝓝 0) := by
        have h2 := hsl.const_mul (- Real.log ‖z‖)
        rw [mul_zero] at h2
        refine squeeze_zero (fun n => mul_nonneg (abs_nonneg _) (hs0 n).le) (fun n => ?_) h2
        rw [psi_abs (rr_pos n) hz]
        exact mul_le_mul_of_nonneg_right (psi_le_L (rr_pos n) hz1 hz0) (hs0 n).le
      have h3 : Tendsto (fun n => dens z * hh (|psi (rr n) z| * s n)) atTop (𝓝 (dens z * hh 0)) :=
        ((hc.tendsto 0).comp h1).const_mul _
      have h4 := (ENNReal.continuous_ofReal.tendsto _).comp h3
      have e0 : dens z * hh 0 = 0 := by simp [hh]
      rw [e0, ENNReal.ofReal_zero] at h4
      exact h4
  rw [lintegral_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < 1 by norm_num))] with n hn
  have := e1 n
  simp only [hs] at this
  rw [this]; exact hn.le

theorem lower {b : ℝ} (hb : 2 < b) :
    ∀ᶠ n in atTop, 2 < modular hh mu (fun z => (psi (rr n) z : EReal)) (1 / (b * (Real.log (1 + RR n) / RR n))) := by
  set c := (b + 2) / 2 with hcdef
  have hc2 : 2 < c := by rw [hcdef]; linarith
  have hcb : c < b := by rw [hcdef]; linarith
  have f1 : ∀ᶠ R : ℝ in atTop, 3 < R ^ (c - 2) := (tendsto_rpow_atTop (by linarith)).eventually_gt_atTop 3
  have f2 : ∀ᶠ R : ℝ in atTop, c ≤ b * ((R - 1) / R) := by
    have h1 : Tendsto (fun R : ℝ => b * (1 - R⁻¹)) atTop (𝓝 (b * (1 - 0))) :=
      (tendsto_const_nhds.sub tendsto_inv_atTop_zero).const_mul b
    rw [sub_zero, mul_one] at h1
    filter_upwards [h1.eventually (lt_mem_nhds hcb), eventually_gt_atTop 0] with R hR hR0
    have : (R - 1) / R = 1 - R⁻¹ := by field_simp
    rw [this]; exact hR.le
  have f3 : ∀ᶠ R : ℝ in atTop, 1 ≤ R := eventually_ge_atTop 1
  have f4 : ∀ᶠ n : ℕ in atTop, 1 ≤ 2⁻¹ * Real.log ((n:ℝ) + 1) := by
    have : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop := tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    exact ((Real.tendsto_log_atTop.comp this).const_mul_atTop (show (0:ℝ) < 2⁻¹ by norm_num)).eventually_ge_atTop 1
  filter_upwards [RR_lim.eventually f1, RR_lim.eventually f2, RR_lim.eventually f3, f4] with n g1 g2 g3 g4
  set R := RR n with hR
  set s := b * (Real.log (1 + R) / R) with hs
  have hlogp : 0 < Real.log (1 + R) := Real.log_pos (by linarith)
  have hs0 : 0 < s := by rw [hs]; positivity
  set r0 := Real.sqrt (rr n) with hr0
  have hr0p : 0 < r0 := Real.sqrt_pos.2 (rr_pos n)
  have hlr : - Real.log r0 = 2⁻¹ * Real.log ((n:ℝ) + 1) := by
    rw [hr0, Real.log_sqrt (rr_pos n).le, rr, one_div, Real.log_inv]; ring
  have hmass := mass_lower hr0p (by rw [hlr]; exact g4)
  have hr1 : r0 < 1 := by
    by_contra h
    have := Real.log_nonneg (not_lt.1 h); linarith
  have hsub : ball (0:ℂ) r0 ⊆ Disc := ball_subset_ball hr1.le
  have hRl : - Real.log r0 ≤ R := by
    rw [hlr, hR, RR]
    have := Real.log_le_log (show (0:ℝ) < n + 1 by positivity) (show (n:ℝ) + 1 ≤ n + 2 by linarith)
    linarith
  have hmass2 : 1 / R ^ 2 ≤ ∫ z in ball (0:ℂ) r0, dens z := by
    refine le_trans ?_ hmass
    have e : Real.log r0 ^ 2 = (- Real.log r0) ^ 2 := by ring
    rw [e]
    have : 1 ≤ - Real.log r0 := by rw [hlr]; exact g4
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hlow : ENNReal.ofReal (hh ((R - 1) * s)) * ENNReal.ofReal (1 / R ^ 2) ≤
      modular hh mu (fun z => (psi (rr n) z : EReal)) (1 / s) := by
    have hdi : IntegrableOn dens (ball (0:ℂ) r0) := by
      have h := dens_int (a := 0) (by norm_num)
      simp only [Real.rpow_zero, one_mul] at h
      exact h.mono_set hsub
    have hmuB : ENNReal.ofReal (1 / R ^ 2) ≤ mu (ball (0:ℂ) r0) := by
      rw [mu, withDensity_apply _ measurableSet_ball, Measure.restrict_restrict measurableSet_ball,
        Set.inter_eq_self_of_subset_left hsub, ← ofReal_integral_eq_lintegral_ofReal hdi]
      · exact ENNReal.ofReal_le_ofReal hmass2
      · filter_upwards [ae_restrict_mem measurableSet_ball] with z hz using dens_nonneg (hsub hz)
    calc _ ≤ ENNReal.ofReal (hh ((R - 1) * s)) * mu (ball (0:ℂ) r0) := mul_le_mul' le_rfl hmuB
      _ = ∫⁻ z in ball (0:ℂ) r0, ENNReal.ofReal (hh ((R - 1) * s)) ∂mu := by rw [setLIntegral_const]
      _ ≤ ∫⁻ z in ball (0:ℂ) r0, ext hh ((psi (rr n) z : EReal).abs / ENNReal.ofReal (1 / s)) ∂mu := by
          refine setLIntegral_mono' measurableSet_ball fun z hz => ?_
          rw [ext_real _ _ _ (by positivity), psi_abs (rr_pos n) (hsub hz)]
          refine ENNReal.ofReal_le_ofReal (hh_mono ?_)
          have hz2 : ‖z‖ ^ 2 ≤ rr n := by
            have h1 : ‖z‖ < r0 := by simpa using hz
            have h2 := Real.sq_sqrt (rr_pos n).le
            rw [← hr0] at h2
            nlinarith [norm_nonneg z]
          have h3 := psi_ge (rr_pos n) hz2
          rw [RR_eq, ← hR] at h3
          rw [div_div_eq_mul_div, div_one]
          exact mul_le_mul_of_nonneg_right h3 hs0.le
      _ ≤ _ := lintegral_mono_set hsub
  refine lt_of_lt_of_le ?_ hlow
  have hexp : (1 + R) ^ c ≤ Real.exp ((R - 1) * s) := by
    rw [Real.rpow_def_of_pos (by linarith)]
    refine Real.exp_le_exp.2 ?_
    have e : (R - 1) * s = Real.log (1 + R) * (b * ((R - 1) / R)) := by rw [hs]; ring
    rw [e]; exact mul_le_mul_of_nonneg_left g2 hlogp.le
  have hR0 : 0 < R := by linarith
  have hpow : R ^ 2 * R ^ (c - 2) ≤ (1 + R) ^ c := by
    have e : R ^ 2 * R ^ (c - 2) = R ^ c := by
      rw [← Real.rpow_natCast, ← Real.rpow_add hR0]; congr 1; push_cast; ring
    rw [e]; exact Real.rpow_le_rpow hR0.le (by linarith) (by linarith)
  have h7 : 2 < hh ((R - 1) * s) * (1 / R ^ 2) := by
    rw [mul_one_div, lt_div_iff₀ (by positivity)]
    unfold hh
    nlinarith [mul_lt_mul_of_pos_left g1 (show 0 < R ^ 2 by positivity)]
  rw [← ENNReal.ofReal_mul (hh_nn (mul_nonneg (by linarith) hs0.le))]
  have e2 : (2:ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  rw [e2]
  exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 h7

theorem kappa_one : kappa hh mu = 1 := by
  refine le_antisymm kappa_le ?_
  have key : ∀ e : ℝ, 0 < e → e < 1 → ENNReal.ofReal (1 - e) ≤ kappa hh mu := by
    intro e he0 he1
    obtain ⟨n, h1, h2⟩ := ((upper (a := 2 - e) (by linarith) (by linarith)).and (lower (b := 2 + e) (by linarith))).exists
    have hR := RR_pos n
    have hl : 0 < Real.log (1 + RR n) / RR n := div_pos (Real.log_pos (by linarith)) hR
    have h3 := kappa_ge (rr_pos n) (mul_pos (show 0 < 2 - e by linarith) hl) (mul_pos (show 0 < 2 + e by linarith) hl) h1 h2
    refine le_trans (ENNReal.ofReal_le_ofReal ?_) h3
    rw [mul_div_mul_right _ _ hl.ne', le_div_iff₀ (by linarith)]
    nlinarith
  have hlim : Tendsto (fun e : ℝ => ENNReal.ofReal (1 - e)) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun e : ℝ => 1 - e) (𝓝[>] 0) (𝓝 (1 - 0)) :=
      (tendsto_const_nhds.sub tendsto_id).mono_left nhdsWithin_le_nhds
    have := (ENNReal.continuous_ofReal.tendsto _).comp h1
    simpa [Function.comp_def] using this
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)] with e he using key e he.1 he.2

theorem final : ∃ (h : ℝ → ℝ) (μ : Measure ℂ), IsWeight h ∧ IsRadonOnDisc μ ∧
    (∀ φ ∈ EnergyClass h, MemOrlicz h μ φ) ∧ kappa h μ = 1 :=
  ⟨hh, mu, hh_weight, fun _ _ _ => lt_of_le_of_lt (measure_mono (Set.subset_univ _)) mu_univ, inclusion, kappa_one⟩

end
end HE

theorem OMA.solution : type_of% @OMA.S_arxiv_2510_16412_c2.main := HE.final
