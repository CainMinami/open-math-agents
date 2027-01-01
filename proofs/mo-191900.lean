import OMAStatements.S_mo_191900
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section
open Filter MeasureTheory Set Complex
open Real (sqrt sqrt_pos sqrt_eq_rpow sqrt_le_sqrt sqrt_mul pi_pos pi_ne_zero two_le_pi)
open scoped Topology Real

namespace OMA.S_mo_191900

-- The real Gaussian, its analytic continuation, and the reflected kernel.
def G (t q : ℝ) : ℝ :=
  Real.exp (-q ^ 2 / (2 * t)) / sqrt (2 * π * t)

def K (z : ℂ) (q : ℝ) : ℂ :=
  exp (-(q : ℂ) ^ 2 / (2 * z)) / ((2 * (π : ℂ) * z) ^ (1 / 2 : ℂ))

def R (z : ℂ) (x y : ℝ) : ℂ :=
  if 0 < x * y then K z (x - y) - K z (x + y) else 0

lemma K_real {t : ℝ} (ht : 0 < t) (q : ℝ) :
    K t q = (G t q : ℂ) := by
  rw [K, G, ofReal_div, ofReal_exp]
  push_cast
  rw [sqrt_eq_rpow, ofReal_cpow (by positivity)]
  push_cast
  congr 2

lemma G_nonneg (t q : ℝ) : 0 ≤ G t q := by
  unfold G
  positivity

lemma G_even (t q : ℝ) : G t (-q) = G t q := by
  simp [G]

lemma G_le {t : ℝ} (ht : 0 < t) {a b : ℝ} (hab : b ^ 2 ≤ a ^ 2) :
    G t a ≤ G t b := by
  unfold G
  gcongr

lemma G_integrable {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (fun u => G t (u - x)) := by
  have h : Integrable (fun u : ℝ => Real.exp (-(1 / (2 * t)) * u ^ 2)) :=
    integrable_exp_neg_mul_sq (by positivity)
  convert (h.div_const (sqrt (2 * π * t))).comp_sub_right x using 1
  ext u
  simp [G]
  ring_nf

lemma G_mass {t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫ y, G t (x - y)) = 1 := by
  have heq : (fun y => G t (x - y)) =
      fun y => Real.exp (-(1 / (2 * t)) * (y - x) ^ 2) / sqrt (2 * π * t) := by
    ext y
    simp [G]
    ring_nf
  rw [heq, integral_div,
    integral_sub_right_eq_self (fun u : ℝ => Real.exp (-(1 / (2*t)) * u^2)) x,
    integral_gaussian]
  have hc : π / (1 / (2*t)) = 2*π*t := by
    field_simp
  rw [hc, div_self (ne_of_gt (sqrt_pos.2 (by positivity)))]

lemma G_product {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y u : ℝ) :
    G s (x-u) * G t (u-y) =
      (Real.exp (-(x-y)^2/(2*(s+t))) /
        (sqrt (2 * π * s) * sqrt (2 * π * t))) *
      Real.exp (-((s+t)/(2*s*t)) * (u-(t*x+s*y)/(s+t))^2) := by
  rw [G, G, div_mul_div_comm, mul_comm (_ / _), ← mul_div_assoc,
    ← Real.exp_add, ← Real.exp_add]
  congr 2
  have hst : 0 < s + t := by positivity
  field_simp
  ring

lemma G_mul_integrable {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    Integrable (fun u => G s (x-u) * G t (u-y)) := by
  simp_rw [G_product hs ht x y]
  apply Integrable.const_mul
  exact (integrable_exp_neg_mul_sq (show 0 < (s+t)/(2*s*t) by positivity)).comp_sub_right _

lemma G_comp {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    (∫ u, G s (x-u) * G t (u-y)) = G (s+t) (x-y) := by
  simp_rw [G_product hs ht x y]
  rw [integral_const_mul,
    integral_sub_right_eq_self (fun u : ℝ => Real.exp (-((s+t)/(2*s*t)) * u^2))
      ((t*x+s*y)/(s+t)), integral_gaussian, G]
  have hπ := pi_pos
  have hst : 0 < s+t := by positivity
  have hs' : sqrt (2 * π * s) ≠ 0 := ne_of_gt (sqrt_pos.2 (by positivity))
  have ht' : sqrt (2 * π * t) ≠ 0 := ne_of_gt (sqrt_pos.2 (by positivity))
  have hst' : sqrt (2 * π * (s+t)) ≠ 0 := ne_of_gt (sqrt_pos.2 (by positivity))
  have hu : sqrt (π / ((s+t)/(2*s*t))) * sqrt (2*π*(s+t)) =
      sqrt (2*π*s) * sqrt (2*π*t) := by
    rw [← sqrt_mul (by positivity), ← sqrt_mul (show 0 ≤ 2*π*s by positivity)]
    congr 1
    field_simp
  rw [div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hs' ht') hst']
  simpa only [mul_assoc] using congrArg (Real.exp (-(x-y)^2/(2*(s+t))) * ·) hu

lemma K_even (z : ℂ) (q : ℝ) : K z (-q) = K z q := by
  simp [K]

lemma K_continuous_space (z : ℂ) : Continuous (K z) := by
  unfold K
  fun_prop

lemma K_norm {t : ℝ} (ht : 0 < t) (q : ℝ) :
    ‖K t q‖ = G t q := by
  rw [K_real ht, norm_real, Real.norm_eq_abs, abs_of_nonneg (G_nonneg t q)]

lemma R_measurable (z : ℂ) :
    Measurable (fun p : ℝ × ℝ => R z p.1 p.2) := by
  apply Measurable.ite
  · exact measurableSet_lt measurable_const (measurable_fst.mul measurable_snd)
  · exact ((K_continuous_space z).measurable.comp
      (measurable_fst.sub measurable_snd)).sub
      ((K_continuous_space z).measurable.comp (measurable_fst.add measurable_snd))
  · exact measurable_const

lemma symmK (z : ℂ) (x y : ℝ) : R z x y = R z y x := by
  rw [R, R, mul_comm y x, add_comm y x, ← neg_sub x y, K_even]

lemma R_hermitian {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    R t x y = star (R t y x) := by
  rw [symmK]
  simp [R, K_real ht, apply_ite star]

lemma R_norm_le {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ‖R t x y‖ ≤ G t (x-y) := by
  by_cases h : 0 < x*y
  · have he := G_le ht (show (x-y)^2 ≤ (x+y)^2 by nlinarith)
    simp only [R, if_pos h, K_real ht, ← ofReal_sub, norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr he)]
    linarith [G_nonneg t (x+y)]
  · simp [R, h, G_nonneg]

lemma G_bound {t : ℝ} (ht : 0 < t) (x : ℝ) :
    G t x ≤ Real.exp (-x^2/(4*t)) / sqrt t := by
  have hπ : 1 ≤ 2 * π := by linarith [two_le_pi]
  unfold G
  rw [neg_div, neg_div]
  gcongr
  · linarith
  · simpa using mul_le_mul_of_nonneg_right hπ ht.le

lemma K_bounded {t : ℝ} (ht : 0 < t) (x y : ℝ) :
    ‖K t (x-y)‖ ≤ G t 0 :=
  (K_norm ht _).trans_le (G_le ht (by simpa using sq_nonneg (x-y)))

lemma R_integrable {t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable (R t x) := by
  apply (G_integrable ht x).mono'
  · exact ((R_measurable t).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
  · exact ae_of_all _ fun u => by
      rw [← G_even t (u-x), neg_sub]
      exact R_norm_le ht x u

def mask (x : ℝ) (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  if 0 < x*y then f y else 0

-- Reflect the data on the half-line containing x across the Dirichlet boundary.
def oddExt (x : ℝ) (f : ℝ → ℂ) (y : ℝ) : ℂ :=
  mask x f y - mask x f (-y)

lemma mask_integrable (x : ℝ) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (mask x f) := by
  change Integrable ({y | 0 < x*y}.indicator f)
  exact hf.indicator (measurableSet_lt measurable_const (measurable_const.mul measurable_id))

lemma oddExt_integrable (x : ℝ) {f : ℝ → ℂ} (hf : Integrable f) :
    Integrable (oddExt x f) :=
  (mask_integrable x hf).sub
    ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable
      (mask_integrable x hf))

lemma integral_R_eq {t : ℝ} (ht : 0 < t) (x : ℝ)
    {f : ℝ → ℂ} (hf : Integrable f) :
    (∫ u, R t x u * f u) =
      ∫ u, K t (x-u) * oddExt x f u := by
  have hb {g : ℝ → ℂ} (hg : Integrable g) :
      Integrable (fun u : ℝ => K t (x-u) * g u) := by
    have hc : Continuous (fun u : ℝ => K t (x-u)) :=
      (K_continuous_space t).comp (by fun_prop : Continuous (fun u : ℝ => x-u))
    exact hg.bdd_mul hc.aestronglyMeasurable (ae_of_all _ (K_bounded ht x))
  have h₁ := hb (mask_integrable x hf)
  have h₂ : Integrable (fun u : ℝ => K t (x-u) * mask x f (-u)) :=
    hb ((Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable
      (mask_integrable x hf))
  have h₃ : Integrable (fun u : ℝ => K t (x+u) * mask x f u) := by
    have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrable_comp_of_integrable h₂
    simpa [Function.comp_def] using h
  have heq : (fun u => R t x u * f u) =
      fun u => K t (x-u) * mask x f u - K t (x+u) * mask x f u := by
    ext u
    by_cases h : 0 < x*u <;> simp [R, mask, h, sub_mul]
  rw [heq, integral_sub h₁ h₃]
  simp_rw [oddExt, mul_sub]
  rw [integral_sub h₁ h₂]
  congr 1
  simpa only [neg_neg, sub_neg_eq_add] using
    (integral_neg_eq_self (fun u : ℝ => K t (x-u) * mask x f (-u)) volume)

lemma K_comp {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    (∫ u, K s (x-u) * K t (u-y)) = K (↑(s+t)) (x-y) := by
  simp_rw [K_real (add_pos hs ht), K_real hs, K_real ht, ← ofReal_mul]
  rw [integral_complex_ofReal, G_comp hs ht]

lemma K_mul_integrable {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    Integrable (fun u => K s (x-u) * K t (u-y)) := by
  simp_rw [K_real hs, K_real ht, ← ofReal_mul]
  exact (G_mul_integrable hs ht x y).ofReal

lemma oddExt_R (z : ℂ) (x y u : ℝ) :
    oddExt x (fun v => R z v y) u =
      if 0 < x*y then K z (u-y) - K z (u+y) else 0 := by
  unfold oddExt mask R
  have h₁ : K z (-u-y) = K z (u+y) := by
    rw [show -u-y = -(u+y) by ring, K_even]
  have h₂ : K z (-u+y) = K z (u-y) := by
    rw [show -u+y = -(u-y) by ring, K_even]
  dsimp only
  rw [h₁, h₂]
  rcases lt_trichotomy x 0 with hx | hx | hx <;>
    rcases lt_trichotomy y 0 with hy | hy | hy <;>
    rcases lt_trichotomy u 0 with hu | hu | hu <;>
    simp_all [mul_pos_iff, mul_neg_iff, K_even, not_lt_of_gt]

lemma R_comp {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y : ℝ) :
    R (↑(s+t)) x y = ∫ u, R s x u * R t u y := by
  have heq : (fun u => R t u y) = R t y := funext fun u => symmK _ _ _
  rw [integral_R_eq hs x (heq ▸ R_integrable ht y)]
  simp_rw [oddExt_R]
  by_cases h : 0 < x*y
  · simp_rw [if_pos h, mul_sub, ← sub_neg_eq_add _ y]
    rw [integral_sub (K_mul_integrable hs ht x y) (K_mul_integrable hs ht x (-y)),
      K_comp hs ht, K_comp hs ht, sub_neg_eq_add, R, if_pos h]
  · simp [R, h]

lemma tendsTo_gaussian {f : ℝ → ℂ} (hf : Integrable f) {x : ℝ}
    (hfx : ContinuousAt f x) :
    Tendsto (fun t : ℝ => ∫ y, K t (x-y) * f y) (𝓝[>] 0) (𝓝 (f x)) := by
  let c : ℝ := (2*π^2)⁻¹
  have hc : 0 < c := by dsimp [c]; positivity
  have hc_lim : Tendsto (fun t : ℝ => c * t⁻¹) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.const_mul_atTop hc
  apply ((Real.tendsto_integral_gaussian_smul' hf hfx).comp hc_lim).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : 0 < t := ht
  have hcoeff : π * (c*t⁻¹) = (2*π*t)⁻¹ := by
    dsimp [c]
    field_simp [pi_ne_zero]
  change (∫ y : ℝ,
    (((π : ℂ) * ↑(c*t⁻¹)) ^ (↑(Module.finrank ℝ ℝ)/2 : ℂ) *
      exp (-(π : ℂ)^2 * ↑(c*t⁻¹) * ↑‖x-y‖^2)) • f y) = _
  congr 1
  ext y
  have hcoeff' : ((π : ℂ) * ↑(c*t⁻¹)) ^ (1/2 : ℂ) =
      (↑(sqrt (2*π*t)) : ℂ)⁻¹ := by
    rw [← ofReal_mul, hcoeff, ← show (↑(1/2 : ℝ) : ℂ) = (1/2 : ℂ) by norm_num,
      ← ofReal_cpow (by positivity), Real.inv_rpow (by positivity : 0 ≤ 2*π*t),
      ← sqrt_eq_rpow, ofReal_inv]
  have hexp : -π^2 * (c*t⁻¹) * ‖x-y‖^2 = -(x-y)^2/(2*t) := by
    rw [Real.norm_eq_abs, sq_abs]
    dsimp [c]
    field_simp [pi_ne_zero]
  rw [Module.finrank_self, Nat.cast_one, smul_eq_mul, hcoeff', ← ofReal_pow,
    ← ofReal_neg, ← ofReal_mul, ← ofReal_pow, ← ofReal_mul,
    hexp, K_real ht', G]
  rw [← ofReal_exp, ← ofReal_inv, ← ofReal_mul]
  congr 2
  ring

lemma oddExt_eq_near {f : ℝ → ℂ} {x : ℝ} (hx : x ≠ 0) :
    oddExt x f =ᶠ[𝓝 x] f := by
  have hmul : ContinuousAt (fun y : ℝ => x*y) x := by fun_prop
  have h : ∀ᶠ y in 𝓝 x, 0 < x*y :=
    ContinuousAt.eventually_lt continuousAt_const hmul (mul_self_pos.mpr hx)
  filter_upwards [h] with y hy
  simp [oddExt, mask, hy, mul_neg, not_lt.mpr (neg_nonpos.mpr hy.le)]

lemma R_tendsTo {f : ℝ → ℂ} (hf : Integrable f) {x : ℝ}
    (hx : x ≠ 0) (hfx : ContinuousAt f x) :
    Tendsto (fun t : ℝ => ∫ y, R t x y * f y) (𝓝[>] 0) (𝓝 (f x)) := by
  have heq := oddExt_eq_near (f := f) hx
  have h := tendsTo_gaussian (oddExt_integrable x hf) (hfx.congr heq.symm)
  rw [heq.eq_of_nhds] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht using (integral_R_eq ht x hf).symm

lemma R_integral_bound {t C : ℝ} (ht : 0 < t)
    (x : ℝ) (f : ℝ → ℂ) (hf : ∀ y, ‖f y‖ ≤ C) :
    ‖∫ y, R t x y * f y‖ ≤ C := by
  calc
    ‖∫ y, R t x y * f y‖ ≤ ∫ y, G t (x-y)*C := by
      apply norm_integral_le_of_norm_le
      · have h := (G_integrable ht x).mul_const C
        simpa only [← G_even t (x-_) , neg_sub] using h
      · exact ae_of_all _ fun y => by
          rw [norm_mul]
          exact mul_le_mul (R_norm_le ht _ _) (hf y) (norm_nonneg _)
            (G_nonneg _ _)
    _ = C := by rw [integral_mul_const, G_mass ht, one_mul]

lemma R_weakIdentity (f g : ℝ → ℂ) (hf : Continuous f)
    (hcf : HasCompactSupport f) (hg : Continuous g) (hcg : HasCompactSupport g) :
    Tendsto (fun t : ℝ => ∫ x, star (g x) * (∫ y, R t x y * f y))
      (𝓝[>] 0) (𝓝 (∫ x, star (g x) * f x)) := by
  obtain ⟨C, hC⟩ := (hcf.isCompact_range hf).isBounded.exists_norm_le
  have hfC (x : ℝ) : ‖f x‖ ≤ C := hC _ ⟨x, rfl⟩
  apply tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖ * C)
  · exact Eventually.of_forall fun t => by
      have hm := (R_measurable t).mul (hf.measurable.comp measurable_snd)
      have hs := hm.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure ℝ))
      exact ((continuous_conj.comp hg).measurable.mul hs.measurable).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact ae_of_all _ fun x => by
      rw [norm_mul, norm_star]
      exact mul_le_mul_of_nonneg_left (R_integral_bound ht x f hfC) (norm_nonneg _)
  · exact (hg.integrable_of_hasCompactSupport hcg).norm.mul_const _
  · filter_upwards [(volume : Measure ℝ).ae_ne 0] with x hx
    exact tendsto_const_nhds.mul
      (R_tendsTo (hf.integrable_of_hasCompactSupport hcf) hx hf.continuousAt)

lemma K_differentiable {z : ℂ} (hz : z ≠ 0)
    (hslit : (2 * (π : ℂ) * z) ∈ slitPlane) (q : ℝ) :
    DifferentiableAt ℂ (fun w : ℂ => K w q) z := by
  have h₁ : DifferentiableAt ℂ (fun w : ℂ => 2 * w) z := by fun_prop
  have h₂ : DifferentiableAt ℂ (fun w : ℂ => 2 * (π : ℂ) * w) z := by fun_prop
  have h₃ : DifferentiableAt ℂ (fun w : ℂ => -(q : ℂ)^2 / (2*w)) z :=
    (differentiableAt_const _).div h₁ (mul_ne_zero (by norm_num) hz)
  exact h₃.cexp.div (h₂.cpow (differentiableAt_const _) hslit)
    (cpow_ne_zero_iff.mpr (Or.inl
      (mul_ne_zero (show 2 * (π : ℂ) ≠ 0 by exact_mod_cast
        (show 2 * π ≠ 0 by positivity)) hz)))

lemma R_holomorphic (x y : ℝ) :
    DifferentiableOn ℂ (fun z => R z x y) {z | 0 < z.re} := by
  intro z hz
  have hz' : 0 < z.re := hz
  have hz₀ : z ≠ 0 := by rintro rfl; simp at hz'
  have hslit : (2 * (π : ℂ) * z) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    left
    simp [mul_re]
    positivity
  by_cases h : 0 < x*y
  · simp only [R, if_pos h]
    exact DifferentiableAt.differentiableWithinAt
      ((K_differentiable hz₀ hslit (x-y)).sub
        (K_differentiable hz₀ hslit (x+y)))
  · simp only [R, if_neg h]
    exact differentiableWithinAt_const _

lemma K_exponent_re (z : ℂ) (q : ℝ) :
    (-(q : ℂ)^2 / (2*z)).re = -(q^2) / 2 * z⁻¹.re := by
  rw [show -(q : ℂ)^2 / (2*z) = ((-(q^2)/2 : ℝ) : ℂ)*z⁻¹ by
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring]
  simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]

lemma R_ne_zero {z : ℂ} (hz : 0 < z.re) :
    R z 1 π ≠ 0 := by
  have hz₀ : z ≠ 0 := by rintro rfl; simp at hz
  have hi : 0 < z⁻¹.re :=
    inv_re z ▸ div_pos hz (normSq_pos.mpr hz₀)
  have hlt : (1-π)^2 < (1+π)^2 := by nlinarith [pi_pos]
  have heq : exp (-(↑(1-π) : ℂ)^2/(2*z)) ≠
      exp (-(↑(1+π) : ℂ)^2/(2*z)) := by
    apply ne_of_apply_ne norm
    simp only [norm_exp, K_exponent_re]
    exact ne_of_gt (Real.exp_lt_exp.mpr (by nlinarith))
  have hd : ((2*(π : ℂ)*z) ^ (1/2 : ℂ)) ≠ 0 := by
    apply cpow_ne_zero_iff.mpr
    left
    exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast pi_ne_zero)) hz₀
  simp only [R, one_mul, if_pos pi_pos, K, ← sub_div]
  exact div_ne_zero (sub_ne_zero.mpr heq) hd

-- At imaginary time the two Gaussian phases differ by one full turn.
lemma R_boundary (z : ℂ) (hz : z = I ∨ z = -I) :
    R z 1 π = 0 := by
  let a : ℂ := -(↑(1-π) : ℂ)^2 / (2*I)
  let b : ℂ := -(↑(1+π) : ℂ)^2 / (2*I)
  have hab : b = a + 2 * (π : ℂ) * I := by
    dsimp [a,b]
    push_cast
    simp only [div_eq_mul_inv, mul_inv_rev, inv_I]
    ring
  have h : exp a = exp b := by
    rw [hab, exp_add, exp_two_pi_mul_I, mul_one]
  simp only [R, one_mul, if_pos pi_pos, K]
  rcases hz with rfl | rfl
  · change exp a / _ - exp b / _ = 0
    rw [h, sub_self]
  · rw [mul_neg, div_neg, div_neg]
    change exp (-a) / _ - exp (-b) / _ = 0
    rw [exp_neg, exp_neg, h, sub_self]

def arc (θ : ℝ) : ℂ :=
  exp ((θ : ℂ)*I)

lemma arc_re (θ : ℝ) : (arc θ).re = Real.cos θ := by
  simp [arc, exp_mul_I, ← ofReal_cos, ← ofReal_sin, mul_re]

lemma K_arc_norm {r : ℝ} (hr : 0 < r) (θ q : ℝ) :
    ‖K ((r : ℂ) * arc θ) q‖ =
      Real.exp (-q^2 * Real.cos θ/(2*r)) / sqrt (2*π*r) := by
  let z : ℂ := (r : ℂ) * arc θ
  have hnorm : ‖z‖ = r := by
    simp [z, arc, norm_exp, mul_re, norm_real,
      Real.norm_eq_abs, abs_of_pos hr]
  have hre : z.re = r*Real.cos θ := by simp [z, mul_re, arc_re]
  have hinv : z⁻¹.re = Real.cos θ / r := by
    rw [inv_re, normSq_eq_norm_sq, hnorm, hre]
    field_simp
  have hden : ‖(2 * (π : ℂ) * z) ^ (1/2 : ℂ)‖ = sqrt (2*π*r) := by
    rw [← show (↑(1/2 : ℝ) : ℂ) = (1/2 : ℂ) by norm_num, norm_cpow_real,
      sqrt_eq_rpow, norm_mul, norm_mul, hnorm, norm_real, Real.norm_eq_abs,
      abs_of_pos pi_pos]
    norm_num
  change ‖K z q‖ = _
  rw [K, norm_div, hden, norm_exp, K_exponent_re, hinv]
  congr 2
  ring

lemma R_arc_bound {r θ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Ioo (-π/2) (π/2)) (x y : ℝ) :
    ‖R ((r : ℂ) * arc θ) x y‖ ≤
      Real.exp (-(x-y)^2 * Real.cos θ/(2*r)) / sqrt (r*Real.cos θ) := by
  have hc := Real.cos_pos_of_mem_Ioo (by simpa only [neg_div] using hθ)
  by_cases h : 0 < x*y
  · let z : ℂ := (r : ℂ) * arc θ
    let b : ℝ := Real.exp (-(x-y)^2 * Real.cos θ/(2*r))
    have hb : 0 ≤ b := Real.exp_nonneg _
    have hle : ‖K z (x+y)‖ ≤ ‖K z (x-y)‖ := by
      dsimp [z]
      rw [K_arc_norm hr, K_arc_norm hr]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul_of_nonneg_right (by nlinarith) hc.le
    have hsin : 0 < sqrt (r*Real.cos θ) := sqrt_pos.2 (mul_pos hr hc)
    have hs : 2 * sqrt (r*Real.cos θ) ≤ sqrt (2*π*r) := calc
      _ = sqrt (4*(r*Real.cos θ)) := by
        rw [sqrt_mul (show 0 ≤ (4:ℝ) by norm_num),
          show sqrt 4 = 2 by rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]]
      _ ≤ _ := by
        apply sqrt_le_sqrt
        have hc' := mul_le_mul_of_nonneg_left (Real.cos_le_one θ) hr.le
        have hp := mul_le_mul_of_nonneg_right two_le_pi hr.le
        linarith
    calc
      ‖R z x y‖ ≤ ‖K z (x-y)‖ + ‖K z (x+y)‖ := by
        simpa only [R, if_pos h] using norm_sub_le (K z (x-y)) (K z (x+y))
      _ ≤ ‖K z (x-y)‖ + ‖K z (x-y)‖ :=
        add_le_add (le_refl _) hle
      _ = (2*b) / sqrt (2*π*r) := by
        dsimp [z,b]
        rw [K_arc_norm hr]
        ring
      _ ≤ b / sqrt (r*Real.cos θ) := by
        apply (div_le_div_iff₀ (sqrt_pos.2 (by positivity)) hsin).2
        simpa only [mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_left hs hb
  · simp only [R, if_neg h, norm_zero]
    positivity

lemma R_isHeatKernel : IsHeatKernel R where
  measurable z _ := R_measurable z
  hermitian _ ht := ae_of_all _ fun p => R_hermitian ht p.1 p.2
  gaussian t ht x y := by
    apply (R_norm_le ht x y).trans
    simpa [Module.finrank_self, Real.norm_eq_abs, sq_abs, sqrt_eq_rpow,
      Real.rpow_neg ht.le, div_eq_mul_inv, mul_comm] using G_bound ht (x-y)
  angularGaussian r θ hr hθ x y := by
    simpa [arc, Module.finrank_self, Real.norm_eq_abs, sq_abs, sqrt_eq_rpow, div_eq_mul_inv,
      Real.rpow_neg (mul_nonneg hr.le (Real.cos_pos_of_mem_Ioo
        (by simpa only [neg_div] using hθ)).le), mul_comm] using R_arc_bound hr hθ x y
  compose _ _ hs ht := ae_of_all _ fun p => R_comp hs ht p.1 p.2
  weakIdentity := R_weakIdentity
  holomorphic := R_holomorphic

lemma arc_boundary : arc (π/2) = I := by
  unfold arc
  push_cast
  exact exp_pi_div_two_mul_I

lemma arc_neg_boundary : arc (-(π/2)) = -I := by
  unfold arc
  push_cast
  rw [← neg_div]
  exact exp_neg_pi_div_two_mul_I

lemma R_continuous_boundary (z : ℂ) (hz : z = I ∨ z = -I) :
    ContinuousAt (fun z => R z 1 π) z := by
  have hz₀ : z ≠ 0 := by rcases hz with rfl | rfl <;> simp
  have hslit : (2 * (π : ℂ) * z) ∈ slitPlane := by
    apply mem_slitPlane_iff.mpr
    right
    rcases hz with rfl | rfl <;>
      simp [mul_im, mul_re, pi_ne_zero]
  simp only [R, one_mul, if_pos pi_pos]
  exact ((K_differentiable hz₀ hslit _).sub
    (K_differentiable hz₀ hslit _)).continuousAt

lemma not_convex_log_R :
    ¬ ConvexOn ℝ (Ioo (-π/2) (π/2))
      (fun θ => Real.log ‖R (arc θ) 1 π‖) := by
  intro h
  let A : ℝ → ℝ := fun θ => ‖R (arc θ) 1 π‖
  have hπ := pi_pos
  have hArc : Continuous arc := by unfold arc; fun_prop
  have hpos {θ : ℝ} (hθ : θ ∈ Ioo (-π/2) (π/2)) : 0 < A θ :=
    norm_pos_iff.mpr (R_ne_zero (arc_re θ ▸ Real.cos_pos_of_mem_Ioo (by simpa only [neg_div] using hθ)))
  have hpos₀ : 0 < A 0 := hpos ⟨by linarith, by linarith⟩
  have h₁ : A (π/2) = 0 := by
    simp [A, arc_boundary, R_boundary _ (Or.inl rfl)]
  have h₂ : A (-(π/2)) = 0 := by
    simp [A, arc_neg_boundary, R_boundary _ (Or.inr rfl)]
  have hc₁ : ContinuousAt A (π/2) :=
    ((R_continuous_boundary _ (Or.inl arc_boundary)).comp hArc.continuousAt).norm
  have hc₂ : ContinuousAt A (-(π/2)) :=
    ((R_continuous_boundary _ (Or.inr arc_neg_boundary)).comp hArc.continuousAt).norm
  have hp : ∀ᶠ θ in 𝓝 (π/2), A θ < A 0 :=
    hc₁.eventually_lt continuousAt_const (h₁ ▸ hpos₀)
  have hm : ∀ᶠ θ in 𝓝 (π/2), A (-θ) < A 0 :=
    (hc₂.comp continuousAt_neg).eventually_lt continuousAt_const (h₂ ▸ hpos₀)
  have hnear : ∀ᶠ θ in 𝓝 (π/2), 0 < θ := Ioi_mem_nhds (by positivity)
  have he : ∀ᶠ θ in 𝓝[<] (π/2), 0 < θ ∧ A θ < A 0 ∧ A (-θ) < A 0 :=
    nhdsWithin_le_nhds (hnear.and (hp.and hm))
  have hbelow : ∀ᶠ θ in 𝓝[<] (π/2), θ < π/2 := self_mem_nhdsWithin
  obtain ⟨θ, hlo, hθ, hplus, hminus⟩ := (hbelow.and he).exists
  have hL : -θ ∈ Ioo (-π/2) (π/2) := ⟨by linarith [show θ < π/2 from hlo], by linarith⟩
  have hR : θ ∈ Ioo (-π/2) (π/2) := ⟨by linarith, hlo⟩
  have hlogL := Real.log_lt_log (hpos hL) hminus
  have hlogR := Real.log_lt_log (hpos hR) hplus
  have hconv := h.2
  have hmid := hconv hL hR (a := (1/2 : ℝ)) (b := (1/2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  change Real.log (A ((1/2 : ℝ) * -θ + (1/2 : ℝ)*θ)) ≤
    (1/2 : ℝ)*Real.log (A (-θ)) + (1/2 : ℝ)*Real.log (A θ) at hmid
  rw [show (1/2 : ℝ) * -θ + (1/2 : ℝ)*θ = 0 by ring] at hmid
  linarith

end OMA.S_mo_191900

open OMA.S_mo_191900 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_191900.main) := by
  intro h
  have hconv := h ℝ R R_isHeatKernel 1 zero_lt_one 1 π
    (by linarith [two_le_pi])
  apply not_convex_log_R
  simpa [arc] using hconv
