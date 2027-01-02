import OMAReductions.R_Erdos30_erdos_30_R1_H1_R2_H1_R1
import Mathlib

-- Step Erdos30.erdos_30.R1.H1.R2.H1.R1.H1: hypothesis H1 of reduction Erdos30.erdos_30.R1.H1.R2.H1.R1
-- Credit: @vcheckk, @cdev9, @JamesSlash
-- Proof overview: 2-step Dirichlet hyperbola bootstrap combining Newman Tauberian theorem for
-- sum_{d <= x} (mu(d)/d) log(x/d) -> 1 (from mo-260235) with Strong PNT for Chebyshev.psi
-- (from Erdos929.erdos_929.variants.rosser.R1.H1.R1.H1) to derive (log U) * |sum_{d<=U} mu(d)/d| -> 0
-- and sum_{d<=U} (-mu(d)/d) log d -> 1.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55f2b0004962688030e0ff0ba1423e88744c7f55/proofs/mo-260235.lean (via LTS Wiki)
-- Credit: @cdev9 (PR #241095)
section

open Complex MeasureTheory Set Filter Topology intervalIntegral
open scoped Interval

namespace OMA.Aux260235

noncomputable def bd (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f (x + c * I)) - (∫ x : ℝ in a..b, f (x + d * I)) +
    I • (∫ y : ℝ in c..d, f (b + y * I)) - I • (∫ y : ℝ in c..d, f (a + y * I))

noncomputable def edgeInv (a b c : ℝ) : ℂ :=
  (((Real.log (b ^ 2 + c ^ 2) - Real.log (a ^ 2 + c ^ 2)) / 2 : ℝ) : ℂ) -
    I * ((Real.arctan (b / c) - Real.arctan (a / c) : ℝ) : ℂ)

lemma ne_zero_of_im {x c : ℝ} (hc : c ≠ 0) : (x : ℂ) + c * I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp at this
  exact hc this

lemma deriv_eq (x c : ℝ) (hc : c ≠ 0) :
    ((((2 * x) / (x ^ 2 + c ^ 2)) / 2 : ℝ) : ℂ) - I * (((1 / c) / (1 + (x / c) ^ 2) : ℝ) : ℂ)
      = ((x : ℂ) + c * I)⁻¹ := by
  have hp : x ^ 2 + c ^ 2 ≠ 0 := by positivity
  have h1 : ((((2 * x) / (x ^ 2 + c ^ 2)) / 2 : ℝ)) = x / (x ^ 2 + c ^ 2) := by
    field_simp
  have h2 : ((1 / c) / (1 + (x / c) ^ 2) : ℝ) = c / (x ^ 2 + c ^ 2) := by
    field_simp
    ring
  rw [h1, h2]
  symm
  apply inv_eq_of_mul_eq_one_left
  have hpc : ((x : ℂ) ^ 2 + (c : ℂ) ^ 2) ≠ 0 := by exact_mod_cast hp
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

lemma integral_edge_inv (a b c : ℝ) (hc : c ≠ 0) :
    ∫ x : ℝ in a..b, ((x : ℂ) + c * I)⁻¹ = edgeInv a b c := by
  unfold edgeInv
  have key : ∀ x : ℝ, HasDerivAt (fun x : ℝ => (((Real.log (x ^ 2 + c ^ 2)) / 2 : ℝ) : ℂ) -
      I * ((Real.arctan (x / c) : ℝ) : ℂ)) (((x : ℂ) + c * I)⁻¹) x := by
    intro x
    have hp : x ^ 2 + c ^ 2 ≠ 0 := by positivity
    rw [← deriv_eq x c hc]
    have h1 : HasDerivAt (fun x : ℝ => Real.log (x ^ 2 + c ^ 2) / 2)
        (((2 * x) / (x ^ 2 + c ^ 2)) / 2) x := by
      have := ((((hasDerivAt_pow 2 x)).add_const (c ^ 2)).log hp).div_const 2
      refine this.congr_deriv ?_
      norm_num
    have h2 : HasDerivAt (fun x : ℝ => Real.arctan (x / c)) ((1 / c) / (1 + (x / c) ^ 2)) x := by
      have := ((hasDerivAt_id x).div_const c).arctan
      refine this.congr_deriv ?_
      simp only [id]
      ring
    exact (h1.ofReal_comp).sub (h2.ofReal_comp.const_mul I)
  rw [integral_eq_sub_of_hasDerivAt (fun x _ => key x)]
  · push_cast
    ring
  · apply ContinuousOn.intervalIntegrable
    apply ContinuousOn.inv₀
    · fun_prop
    · intro x _
      exact ne_zero_of_im hc

lemma vert_inv (b y : ℝ) : ((b : ℂ) + y * I)⁻¹ = -I * ((y : ℂ) + ((-b : ℝ) : ℂ) * I)⁻¹ := by
  have : (b : ℂ) + y * I = I * ((y : ℂ) + ((-b : ℝ) : ℂ) * I) := by
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [this, mul_inv]
  have : I⁻¹ = -I := Complex.inv_I
  rw [this]

lemma arctan_add_inv_pos {u : ℝ} (hu : 0 < u) : Real.arctan u + Real.arctan (1 / u) = Real.pi / 2 := by
  rw [one_div, Real.arctan_inv_of_pos hu]
  ring

lemma arctan_add_inv_neg {u : ℝ} (hu : u < 0) :
    Real.arctan u + Real.arctan (1 / u) = -(Real.pi / 2) := by
  rw [one_div, Real.arctan_inv_of_neg hu]
  ring

theorem bd_inv {a b c d : ℝ} (ha : a < 0) (hb : 0 < b) (hc : c < 0) (hd : 0 < d) :
    bd (fun z => z⁻¹) a b c d = 2 * Real.pi * I := by
  unfold bd
  simp only [smul_eq_mul]
  have e1 : ∫ y : ℝ in c..d, ((b : ℂ) + y * I)⁻¹ = -I * edgeInv c d (-b) := by
    simp_rw [vert_inv b]
    rw [intervalIntegral.integral_const_mul, integral_edge_inv c d (-b) (by linarith)]
  have e2 : ∫ y : ℝ in c..d, ((a : ℂ) + y * I)⁻¹ = -I * edgeInv c d (-a) := by
    simp_rw [vert_inv a]
    rw [intervalIntegral.integral_const_mul, integral_edge_inv c d (-a) (by linarith)]
  rw [e1, e2, integral_edge_inv a b c hc.ne, integral_edge_inv a b d hd.ne']
  unfold edgeInv
  -- arctan identities
  have t1 : Real.arctan (b / d) + Real.arctan (d / b) = Real.pi / 2 := by
    have := arctan_add_inv_pos (div_pos hb hd); rwa [one_div_div] at this
  have t2 : Real.arctan (b / c) + Real.arctan (c / b) = -(Real.pi / 2) := by
    have := arctan_add_inv_neg (div_neg_of_pos_of_neg hb hc); rwa [one_div_div] at this
  have t3 : Real.arctan (a / c) + Real.arctan (c / a) = Real.pi / 2 := by
    have := arctan_add_inv_pos (div_pos_of_neg_of_neg ha hc); rwa [one_div_div] at this
  have t4 : Real.arctan (a / d) + Real.arctan (d / a) = -(Real.pi / 2) := by
    have := arctan_add_inv_neg (div_neg_of_neg_of_pos ha hd); rwa [one_div_div] at this
  have n1 : Real.arctan (d / -b) = -Real.arctan (d / b) := by rw [div_neg, Real.arctan_neg]
  have n2 : Real.arctan (c / -b) = -Real.arctan (c / b) := by rw [div_neg, Real.arctan_neg]
  have n3 : Real.arctan (d / -a) = -Real.arctan (d / a) := by rw [div_neg, Real.arctan_neg]
  have n4 : Real.arctan (c / -a) = -Real.arctan (c / a) := by rw [div_neg, Real.arctan_neg]
  rw [n1, n2, n3, n4]
  have s1 : (-b) ^ 2 = b ^ 2 := by ring
  have s2 : (-a) ^ 2 = a ^ 2 := by ring
  rw [s1, s2, add_comm (d ^ 2) (b ^ 2), add_comm (d ^ 2) (a ^ 2), add_comm (c ^ 2) (b ^ 2),
    add_comm (c ^ 2) (a ^ 2)]
  generalize Real.arctan (b / c) = p1 at *
  generalize Real.arctan (c / b) = p2 at *
  generalize Real.arctan (a / c) = p3 at *
  generalize Real.arctan (c / a) = p4 at *
  generalize Real.arctan (b / d) = p5 at *
  generalize Real.arctan (d / b) = p6 at *
  generalize Real.arctan (a / d) = p7 at *
  generalize Real.arctan (d / a) = p8 at *
  generalize Real.log (a ^ 2 + c ^ 2) = q1
  generalize Real.log (b ^ 2 + c ^ 2) = q2
  generalize Real.log (a ^ 2 + d ^ 2) = q3
  generalize Real.log (b ^ 2 + d ^ 2) = q4
  apply Complex.ext
  · simp
    ring_nf
  · simp
    linear_combination t1 - t2 + t3 - t4


def edgeOK (f : ℂ → ℂ) (a b c d : ℝ) : Prop :=
  IntervalIntegrable (fun x : ℝ => f (x + c * I)) volume a b ∧
  IntervalIntegrable (fun x : ℝ => f (x + d * I)) volume a b ∧
  IntervalIntegrable (fun y : ℝ => f (b + y * I)) volume c d ∧
  IntervalIntegrable (fun y : ℝ => f (a + y * I)) volume c d

lemma ii_horiz (f : ℂ → ℂ) (a b c : ℝ) (S : Set ℂ) (hf : ContinuousOn f S)
    (hS : ∀ x ∈ [[a, b]], (x : ℂ) + c * I ∈ S) :
    IntervalIntegrable (fun x : ℝ => f (x + c * I)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact hf.comp (by fun_prop) (fun x hx => hS x hx)

lemma ii_vert (f : ℂ → ℂ) (b c d : ℝ) (S : Set ℂ) (hf : ContinuousOn f S)
    (hS : ∀ y ∈ [[c, d]], (b : ℂ) + y * I ∈ S) :
    IntervalIntegrable (fun y : ℝ => f (b + y * I)) volume c d := by
  apply ContinuousOn.intervalIntegrable
  exact hf.comp (by fun_prop) (fun x hx => hS x hx)

lemma ne_zero_of_re {b y : ℝ} (hb : b ≠ 0) : (b : ℂ) + y * I ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  exact hb this

lemma edgeOK_of_contOn (f : ℂ → ℂ) {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (hf : ContinuousOn f ([[a, b]] ×ℂ [[c, d]] \ {0})) : edgeOK f a b c d := by
  refine ⟨ii_horiz f a b c _ hf ?_, ii_horiz f a b d _ hf ?_, ii_vert f b c d _ hf ?_,
    ii_vert f a c d _ hf ?_⟩
  · intro x hx
    refine ⟨?_, ne_zero_of_im hc⟩
    simp [mem_reProdIm, hx]
  · intro x hx
    refine ⟨?_, ne_zero_of_im hd⟩
    simp [mem_reProdIm, hx]
  · intro y hy
    refine ⟨?_, ne_zero_of_re hb⟩
    simp [mem_reProdIm, hy]
  · intro y hy
    refine ⟨?_, ne_zero_of_re ha⟩
    simp [mem_reProdIm, hy]

lemma bd_add (f g : ℂ → ℂ) {a b c d : ℝ} (hf : edgeOK f a b c d) (hg : edgeOK g a b c d) :
    bd (fun z => f z + g z) a b c d = bd f a b c d + bd g a b c d := by
  unfold bd
  rw [intervalIntegral.integral_add hf.1 hg.1, intervalIntegral.integral_add hf.2.1 hg.2.1,
    intervalIntegral.integral_add hf.2.2.1 hg.2.2.1, intervalIntegral.integral_add hf.2.2.2 hg.2.2.2]
  simp only [smul_eq_mul]
  ring

lemma bd_sub (f g : ℂ → ℂ) {a b c d : ℝ} (hf : edgeOK f a b c d) (hg : edgeOK g a b c d) :
    bd (fun z => f z - g z) a b c d = bd f a b c d - bd g a b c d := by
  unfold bd
  rw [intervalIntegral.integral_sub hf.1 hg.1, intervalIntegral.integral_sub hf.2.1 hg.2.1,
    intervalIntegral.integral_sub hf.2.2.1 hg.2.2.1, intervalIntegral.integral_sub hf.2.2.2 hg.2.2.2]
  simp only [smul_eq_mul]
  ring

lemma bd_const_mul (k : ℂ) (f : ℂ → ℂ) (a b c d : ℝ) :
    bd (fun z => k * f z) a b c d = k * bd f a b c d := by
  unfold bd
  simp only [intervalIntegral.integral_const_mul, smul_eq_mul]
  ring

lemma bd_congr (f g : ℂ → ℂ) {a b c d : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h : ∀ z, z ≠ 0 → f z = g z) : bd f a b c d = bd g a b c d := by
  unfold bd
  have e1 : (fun x : ℝ => f (x + c * I)) = fun x : ℝ => g (x + c * I) :=
    funext fun x => h _ (ne_zero_of_im hc)
  have e2 : (fun x : ℝ => f (x + d * I)) = fun x : ℝ => g (x + d * I) :=
    funext fun x => h _ (ne_zero_of_im hd)
  have e3 : (fun y : ℝ => f (b + y * I)) = fun y : ℝ => g (b + y * I) :=
    funext fun y => h _ (ne_zero_of_re hb)
  have e4 : (fun y : ℝ => f (a + y * I)) = fun y : ℝ => g (a + y * I) :=
    funext fun y => h _ (ne_zero_of_re ha)
  rw [e1, e2, e3, e4]

lemma bd_zero (ψ : ℂ → ℂ) (a b c d : ℝ) (Hc : ContinuousOn ψ ([[a, b]] ×ℂ [[c, d]]))
    (Hd : ∀ z ∈ [[a, b]] ×ℂ [[c, d]], z ≠ 0 → DifferentiableAt ℂ ψ z) : bd ψ a b c d = 0 := by
  have := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable ψ
    ((a : ℂ) + c * I) ((b : ℂ) + d * I) {0} (countable_singleton 0) (by simpa using Hc)
    (fun x hx => Hd x (by
      have h1 := hx.1
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add] at h1
      exact reProdIm_subset_iff.2 (Set.prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self) h1)
      hx.2)
  simpa [bd] using this

theorem bd_cauchy (Φ : ℂ → ℂ) (R : ℝ) {a b c d : ℝ} (ha : a < 0) (hb : 0 < b) (hc : c < 0)
    (hd : 0 < d) (hΦ : ∀ z ∈ [[a, b]] ×ℂ [[c, d]], DifferentiableAt ℂ Φ z) :
    bd (fun z => Φ z * (z⁻¹ + z / R ^ 2)) a b c d = 2 * Real.pi * I * Φ 0 := by
  have h0 : (0 : ℂ) ∈ [[a, b]] ×ℂ [[c, d]] := by
    simp only [mem_reProdIm, zero_re, zero_im]
    exact ⟨⟨by simp [ha.le], by simp [hb.le]⟩, ⟨by simp [hc.le], by simp [hd.le]⟩⟩
  rw [bd_congr _ (fun z => (dslope Φ 0 z + Φ z * z / R ^ 2) + Φ 0 * z⁻¹) ha.ne hb.ne' hc.ne hd.ne'
    (fun z hz => by
      rw [dslope_of_ne _ hz, slope_def_field]
      field_simp
      ring)]
  have hψc : ContinuousOn (fun z => dslope Φ 0 z + Φ z * z / R ^ 2) ([[a, b]] ×ℂ [[c, d]]) := by
    intro z hz
    apply ContinuousAt.continuousWithinAt
    apply ContinuousAt.add
    · rcases eq_or_ne z 0 with rfl | hz0
      · exact continuousAt_dslope_same.2 (hΦ 0 h0)
      · exact (continuousAt_dslope_of_ne hz0).2 (hΦ z hz).continuousAt
    · exact (((hΦ z hz).continuousAt).mul continuousAt_id).div_const _
  rw [bd_add _ _ (edgeOK_of_contOn _ ha.ne hb.ne' hc.ne hd.ne' (hψc.mono sdiff_subset))
    (edgeOK_of_contOn _ ha.ne hb.ne' hc.ne hd.ne' ?_)]
  · rw [bd_const_mul, bd_inv ha hb hc hd, bd_zero _ a b c d hψc ?_]
    · ring
    · intro z hz hz0
      apply DifferentiableAt.add
      · exact (differentiableAt_dslope_of_ne hz0).2 (hΦ z hz)
      · exact ((hΦ z hz).mul differentiableAt_id).div_const _
  · intro z hz
    apply ContinuousAt.continuousWithinAt
    exact continuousAt_const.mul (continuousAt_inv₀ hz.2)


/-! Newman part A: definitions and basic bounds -/

noncomputable def gT (f : ℝ → ℂ) (T : ℝ) (z : ℂ) : ℂ := ∫ u in (0 : ℝ)..T, f u * cexp (-z * u)

noncomputable def lap (f : ℝ → ℂ) (z : ℂ) : ℂ := ∫ u in Ioi (0 : ℝ), f u * cexp (-z * u)

noncomputable def KK (R : ℝ) (z : ℂ) : ℂ := z⁻¹ + z / R ^ 2

lemma norm_cexp_neg_mul (z : ℂ) (u : ℝ) : ‖cexp (-z * u)‖ = Real.exp (-z.re * u) := by
  rw [Complex.norm_exp]
  congr 1
  simp

lemma norm_cexp_mul (z : ℂ) (T : ℝ) : ‖cexp (z * T)‖ = Real.exp (z.re * T) := by
  rw [Complex.norm_exp]
  congr 1
  simp

lemma integrand_bound (f : ℝ → ℂ) (hf1 : ∀ u, ‖f u‖ ≤ 1) (z : ℂ) (u : ℝ) :
    ‖f u * cexp (-z * u)‖ ≤ Real.exp (-z.re * u) := by
  rw [norm_mul, norm_cexp_neg_mul]
  exact mul_le_of_le_one_left (by positivity) (hf1 u)

lemma intOn (f : ℝ → ℂ) (hfm : Measurable f) (hf1 : ∀ u, ‖f u‖ ≤ 1) {z : ℂ} (hz : 0 < z.re)
    (a : ℝ) : IntegrableOn (fun u => f u * cexp (-z * u)) (Ioi a) := by
  refine Integrable.mono' (exp_neg_integrableOn_Ioi a hz) ?_ ?_
  · exact (hfm.mul (by fun_prop)).aestronglyMeasurable
  · exact Eventually.of_forall (fun u => integrand_bound f hf1 z u)

lemma tail_eq (f : ℝ → ℂ) (hfm : Measurable f) (hf1 : ∀ u, ‖f u‖ ≤ 1) {z : ℂ} (hz : 0 < z.re)
    (T : ℝ) : lap f z - gT f T z = ∫ u in Ioi T, f u * cexp (-z * u) := by
  rw [lap, gT, ← intervalIntegral.integral_interval_add_Ioi (intOn f hfm hf1 hz 0)
    (intOn f hfm hf1 hz T)]
  ring

lemma Bplus (f : ℝ → ℂ) (hfm : Measurable f) (hf1 : ∀ u, ‖f u‖ ≤ 1) {z : ℂ} (hz : 0 < z.re)
    (T : ℝ) : ‖lap f z - gT f T z‖ * Real.exp (z.re * T) ≤ 1 / z.re := by
  rw [tail_eq f hfm hf1 hz T]
  have h1 : ‖∫ u in Ioi T, f u * cexp (-z * u)‖ ≤ ∫ u in Ioi T, Real.exp (-z.re * u) :=
    norm_integral_le_of_norm_le (exp_neg_integrableOn_Ioi T hz)
      (Eventually.of_forall (fun u => integrand_bound f hf1 z u))
  have h2 : ∫ u in Ioi T, Real.exp (-z.re * u) = Real.exp (-z.re * T) / z.re := by
    rw [integral_exp_mul_Ioi (by linarith) T]
    rw [div_neg, neg_div, neg_neg]
  rw [h2] at h1
  calc ‖∫ u in Ioi T, f u * cexp (-z * u)‖ * Real.exp (z.re * T)
      ≤ Real.exp (-z.re * T) / z.re * Real.exp (z.re * T) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 1 / z.re := by
        rw [div_mul_eq_mul_div, ← Real.exp_add]
        simp

lemma integral_exp_neg (x T : ℝ) (hx : x ≠ 0) :
    ∫ u in (0 : ℝ)..T, Real.exp (-x * u) = (Real.exp (-x * T) - 1) / (-x) := by
  have key : ∀ u : ℝ, HasDerivAt (fun u => Real.exp (-x * u) / (-x)) (Real.exp (-x * u)) u := by
    intro u
    have := (((hasDerivAt_id u).const_mul (-x)).exp).div_const (-x)
    refine this.congr_deriv ?_
    field_simp
    simp
  rw [integral_eq_sub_of_hasDerivAt (fun u _ => key u) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp
  ring

lemma Bminus (f : ℝ → ℂ) (hf1 : ∀ u, ‖f u‖ ≤ 1) {z : ℂ} (hz : z.re < 0) {T : ℝ} (hT : 0 ≤ T) :
    ‖gT f T z‖ * Real.exp (z.re * T) ≤ 1 / (-z.re) := by
  have h1 : ‖gT f T z‖ ≤ ∫ u in (0 : ℝ)..T, Real.exp (-z.re * u) :=
    intervalIntegral.norm_integral_le_of_norm_le hT
      (Eventually.of_forall (fun u _ => integrand_bound f hf1 z u))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [integral_exp_neg _ _ hz.ne] at h1
  calc ‖gT f T z‖ * Real.exp (z.re * T)
      ≤ (Real.exp (-z.re * T) - 1) / (-z.re) * Real.exp (z.re * T) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = (1 - Real.exp (z.re * T)) / (-z.re) := by
        rw [div_mul_eq_mul_div, sub_mul, ← Real.exp_add]
        simp
    _ ≤ 1 / (-z.re) := by
        apply div_le_div_of_nonneg_right _ (by linarith)
        linarith [Real.exp_pos (z.re * T)]

lemma gT_diff (f : ℝ → ℂ) (hfm : Measurable f) (hf1 : ∀ u, ‖f u‖ ≤ 1) (T : ℝ) :
    Differentiable ℂ (gT f T) := by
  intro z0
  have hmeas : ∀ w : ℂ, AEStronglyMeasurable (fun u : ℝ => f u * cexp (-w * u))
      (volume.restrict (Ι 0 T)) := fun w => (hfm.mul (by fun_prop)).aestronglyMeasurable
  have hint : IntervalIntegrable (fun u : ℝ => f u * cexp (-z0 * u)) volume 0 T := by
    refine IntervalIntegrable.mono_fun' (g := fun u => Real.exp (-z0.re * u))
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (hmeas z0) (Eventually.of_forall (fun u => integrand_bound f hf1 z0 u))
  have := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := T)
    (F := fun w u => f u * cexp (-w * u)) (F' := fun w u => f u * (cexp (-w * u) * (-u)))
    (x₀ := z0) (s := Metric.ball z0 1)
    (bound := fun u => Real.exp ((‖z0‖ + 1) * |u|) * |u|)
    (Metric.ball_mem_nhds z0 one_pos) (Eventually.of_forall hmeas) hint
    ((hfm.mul (by fun_prop)).aestronglyMeasurable) ?_
    (Continuous.intervalIntegrable (by fun_prop) _ _) ?_
  · exact this.2.differentiableAt
  · refine Eventually.of_forall (fun t _ w hw => ?_)
    rw [norm_mul, norm_mul, norm_cexp_neg_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
    have hw' : ‖w‖ ≤ ‖z0‖ + 1 := by
      have := norm_sub_norm_le w z0
      rw [Metric.mem_ball, dist_eq_norm] at hw
      linarith
    have hre : -w.re * t ≤ (‖z0‖ + 1) * |t| := by
      have a1 : -w.re * t ≤ |w.re| * |t| := by
        rw [← abs_mul]
        have := neg_abs_le (w.re * t)
        linarith [le_abs_self (w.re * t)]
      have a2 : |w.re| ≤ ‖z0‖ + 1 := (Complex.abs_re_le_norm w).trans hw'
      nlinarith [abs_nonneg t]
    calc ‖f t‖ * (Real.exp (-w.re * t) * |t|) ≤ 1 * (Real.exp ((‖z0‖ + 1) * |t|) * |t|) := by
          apply mul_le_mul (hf1 t) _ (by positivity) zero_le_one
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hre) (abs_nonneg t)
      _ = Real.exp ((‖z0‖ + 1) * |t|) * |t| := one_mul _
  · refine Eventually.of_forall (fun t _ w _ => ?_)
    have := (((hasDerivAt_id w).neg.mul_const (t : ℂ)).cexp).const_mul (f t)
    refine this.congr_deriv ?_
    simp

lemma norm_add_mul_I' (x y : ℝ) : ‖(x : ℂ) + y * I‖ = Real.sqrt (x ^ 2 + y ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_add_mul_I]

lemma K_horiz {R : ℝ} (hR : 0 < R) (x y : ℝ) (hy : y ^ 2 = R ^ 2) :
    ‖KK R ((x : ℂ) + y * I)‖ ≤ 2 * |x| / R ^ 2 := by
  have hy0 : y ≠ 0 := by
    intro h; rw [h] at hy; nlinarith
  have hz : (x : ℂ) + y * I ≠ 0 := ne_zero_of_im hy0
  have hR2 : (R : ℂ) ^ 2 ≠ 0 := by exact_mod_cast (pow_pos hR 2).ne'
  have hy' : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by exact_mod_cast hy
  have hR0 : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have e1 : KK R ((x : ℂ) + y * I) = ((R : ℂ) ^ 2 + ((x : ℂ) + y * I) ^ 2) /
      ((R : ℂ) ^ 2 * ((x : ℂ) + y * I)) := by
    unfold KK
    field_simp
  have e2 : (R : ℂ) ^ 2 + ((x : ℂ) + y * I) ^ 2 = (x : ℂ) * ((x : ℂ) + (2 * y : ℝ) * I) := by
    push_cast
    linear_combination (-1 : ℂ) * hy' + (y : ℂ) ^ 2 * I_sq
  have e : KK R ((x : ℂ) + y * I) = (x : ℂ) * ((x : ℂ) + (2 * y : ℝ) * I) /
      ((R : ℂ) ^ 2 * ((x : ℂ) + y * I)) := by rw [e1, e2]
  rw [e, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, norm_add_mul_I', norm_add_mul_I']
  have hpos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.2 (by positivity)
  have hle : Real.sqrt (x ^ 2 + (2 * y) ^ 2) ≤ 2 * Real.sqrt (x ^ 2 + y ^ 2) := by
    rw [show (2 : ℝ) * Real.sqrt (x ^ 2 + y ^ 2) = Real.sqrt (4 * (x ^ 2 + y ^ 2)) by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)] ]
    exact Real.sqrt_le_sqrt (by nlinarith)
  rw [sq_abs, div_le_div_iff₀ (by positivity) (by positivity)]
  have : |x| * Real.sqrt (x ^ 2 + (2 * y) ^ 2) ≤ |x| * (2 * Real.sqrt (x ^ 2 + y ^ 2)) :=
    mul_le_mul_of_nonneg_left hle (abs_nonneg x)
  nlinarith [abs_nonneg x, pow_pos hR 2]

lemma K_vert {R : ℝ} (hR : 0 < R) (s y : ℝ) (hs : |s| = R) (hy : |y| ≤ R) :
    ‖KK R ((s : ℂ) + y * I)‖ ≤ 3 / R := by
  unfold KK
  have hn1 : R ≤ ‖(s : ℂ) + y * I‖ := by
    rw [norm_add_mul_I']
    rw [← hs]
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hn2 : ‖(s : ℂ) + y * I‖ ≤ 2 * R := by
    calc ‖(s : ℂ) + y * I‖ ≤ ‖(s : ℂ)‖ + ‖(y : ℂ) * I‖ := norm_add_le _ _
      _ = |s| + |y| := by simp
      _ ≤ 2 * R := by linarith
  have hz : 0 < ‖(s : ℂ) + y * I‖ := lt_of_lt_of_le hR hn1
  calc ‖((s : ℂ) + y * I)⁻¹ + ((s : ℂ) + y * I) / (R : ℂ) ^ 2‖
      ≤ ‖((s : ℂ) + y * I)⁻¹‖ + ‖((s : ℂ) + y * I) / (R : ℂ) ^ 2‖ := norm_add_le _ _
    _ = 1 / ‖(s : ℂ) + y * I‖ + ‖(s : ℂ) + y * I‖ / R ^ 2 := by
        rw [norm_inv, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR,
          one_div]
    _ ≤ 1 / R + 2 * R / R ^ 2 := by
        gcongr
    _ = 3 / R := by
        field_simp
        ring


/-! Newman part B: assembly -/

lemma iiH (f : ℂ → ℂ) (a b y : ℝ) (h : ∀ x ∈ [[a, b]], ContinuousAt f ((x : ℂ) + y * I)) :
    IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + y * I)) volume a b := by
  apply ContinuousOn.intervalIntegrable
  intro x hx
  exact (ContinuousAt.comp (g := f) (f := fun x : ℝ => (x : ℂ) + y * I) (h x hx)
    (by fun_prop)).continuousWithinAt

lemma iiV (f : ℂ → ℂ) (x c d : ℝ) (h : ∀ y ∈ [[c, d]], ContinuousAt f ((x : ℂ) + y * I)) :
    IntervalIntegrable (fun y : ℝ => f ((x : ℂ) + y * I)) volume c d := by
  apply ContinuousOn.intervalIntegrable
  intro y hy
  exact (ContinuousAt.comp (g := f) (f := fun y : ℝ => (x : ℂ) + y * I) (h y hy)
    (by fun_prop)).continuousWithinAt

lemma cexp_tendsto_zero {z : ℂ} (hz : z.re < 0) :
    Tendsto (fun T : ℝ => cexp (z * T)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_cexp_mul]
  exact Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hz)

lemma dct_edge (φ : ℂ → ℂ) (p : ℝ → ℂ) (hp : Continuous p) (a b : ℝ)
    (hφ : ∀ t ∈ [[a, b]], ContinuousAt φ (p t)) (hre : ∀ t ∈ [[a, b]], (p t).re ≤ 0)
    (hz : ∀ t ∈ [[a, b]], (p t).re < 0 ∨ φ (p t) = 0) :
    Tendsto (fun T : ℝ => ∫ t in a..b, φ (p t) * cexp (p t * T)) atTop (𝓝 0) := by
  have hc : ContinuousOn (fun t => φ (p t)) [[a, b]] := fun t ht =>
    ((hφ t ht).comp hp.continuousAt).continuousWithinAt
  have key := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
    (a := a) (b := b) (l := atTop) (f := fun _ => (0 : ℂ))
    (F := fun (T : ℝ) t => φ (p t) * cexp (p t * T)) (fun t => ‖φ (p t)‖) ?_ ?_ ?_ ?_
  · simpa using key
  · refine Eventually.of_forall (fun T => ?_)
    have : ContinuousOn (fun t => φ (p t) * cexp (p t * T)) [[a, b]] :=
      hc.mul (by fun_prop)
    exact (this.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
  · filter_upwards [eventually_ge_atTop 0] with T hT
    refine Eventually.of_forall (fun t ht => ?_)
    rw [norm_mul, norm_cexp_mul]
    have h1 : Real.exp ((p t).re * T) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (hre t (uIoc_subset_uIcc ht)) hT
    exact mul_le_of_le_one_right (norm_nonneg _) h1
  · exact (hc.norm).intervalIntegrable
  · refine Eventually.of_forall (fun t ht => ?_)
    rcases hz t (uIoc_subset_uIcc ht) with h | h
    · simpa using (cexp_tendsto_zero h).const_mul (φ (p t))
    · simp [h]

lemma bnd_HP (f : ℝ → ℂ) (hfm : Measurable f) (hf1 : ∀ u, ‖f u‖ ≤ 1) (G : ℂ → ℂ)
    (hlap : ∀ z : ℂ, 0 < z.re → lap f z = G z) {R : ℝ} (hR : 0 < R) (T y : ℝ) (hy : y ^ 2 = R ^ 2) :
    ‖∫ x : ℝ in (0 : ℝ)..R, (G ((x : ℂ) + y * I) - gT f T ((x : ℂ) + y * I)) *
      cexp (((x : ℂ) + y * I) * T) * (((x : ℂ) + y * I)⁻¹ + ((x : ℂ) + y * I) / (R : ℂ) ^ 2)‖
      ≤ 2 / R := by
  have key : ∀ x ∈ Ι (0 : ℝ) R, ‖(G ((x : ℂ) + y * I) - gT f T ((x : ℂ) + y * I)) *
      cexp (((x : ℂ) + y * I) * T) * (((x : ℂ) + y * I)⁻¹ + ((x : ℂ) + y * I) / (R : ℂ) ^ 2)‖
      ≤ 2 / R ^ 2 := by
    intro x hx
    rw [uIoc_of_le hR.le] at hx
    have hx0 : 0 < x := hx.1
    have hre : ((x : ℂ) + y * I).re = x := by simp
    rw [← hlap _ (by rw [hre]; exact hx0), norm_mul, norm_mul, norm_cexp_mul, hre]
    have h1 := Bplus f hfm hf1 (z := (x : ℂ) + y * I) (by rw [hre]; exact hx0) T
    rw [hre] at h1
    have h2 : ‖KK R ((x : ℂ) + y * I)‖ ≤ 2 * |x| / R ^ 2 := K_horiz hR x y hy
    unfold KK at h2
    rw [abs_of_pos hx0] at h2
    calc ‖lap f ((x : ℂ) + y * I) - gT f T ((x : ℂ) + y * I)‖ * Real.exp (x * T) *
          ‖((x : ℂ) + y * I)⁻¹ + ((x : ℂ) + y * I) / (R : ℂ) ^ 2‖ ≤ (1 / x) * (2 * x / R ^ 2) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 2 / R ^ 2 := by field_simp
  have := intervalIntegral.norm_integral_le_of_norm_le_const key
  rw [sub_zero, abs_of_pos hR] at this
  calc _ ≤ 2 / R ^ 2 * R := this
    _ = 2 / R := by field_simp

lemma bnd_VP (f : ℝ → ℂ) (hfm : Measurable f) (hf1 : ∀ u, ‖f u‖ ≤ 1) (G : ℂ → ℂ)
    (hlap : ∀ z : ℂ, 0 < z.re → lap f z = G z) {R : ℝ} (hR : 0 < R) (T : ℝ) :
    ‖∫ y : ℝ in (-R)..R, (G ((R : ℂ) + y * I) - gT f T ((R : ℂ) + y * I)) *
      cexp (((R : ℂ) + y * I) * T) * (((R : ℂ) + y * I)⁻¹ + ((R : ℂ) + y * I) / (R : ℂ) ^ 2)‖
      ≤ 6 / R := by
  have key : ∀ y ∈ Ι (-R) R, ‖(G ((R : ℂ) + y * I) - gT f T ((R : ℂ) + y * I)) *
      cexp (((R : ℂ) + y * I) * T) * (((R : ℂ) + y * I)⁻¹ + ((R : ℂ) + y * I) / (R : ℂ) ^ 2)‖
      ≤ 3 / R ^ 2 := by
    intro y hy
    rw [uIoc_of_le (by linarith)] at hy
    have hy' : |y| ≤ R := abs_le.2 ⟨hy.1.le, hy.2⟩
    have hre : ((R : ℂ) + y * I).re = R := by simp
    rw [← hlap _ (by rw [hre]; exact hR), norm_mul, norm_mul, norm_cexp_mul, hre]
    have h1 := Bplus f hfm hf1 (z := (R : ℂ) + y * I) (by rw [hre]; exact hR) T
    rw [hre] at h1
    have h2 : ‖KK R ((R : ℂ) + y * I)‖ ≤ 3 / R := K_vert hR R y (abs_of_pos hR) hy'
    unfold KK at h2
    calc ‖lap f ((R : ℂ) + y * I) - gT f T ((R : ℂ) + y * I)‖ * Real.exp (R * T) *
          ‖((R : ℂ) + y * I)⁻¹ + ((R : ℂ) + y * I) / (R : ℂ) ^ 2‖ ≤ (1 / R) * (3 / R) :=
          mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 3 / R ^ 2 := by field_simp
  have := intervalIntegral.norm_integral_le_of_norm_le_const key
  rw [sub_neg_eq_add, abs_of_pos (by linarith : 0 < R + R)] at this
  calc _ ≤ 3 / R ^ 2 * (R + R) := this
    _ = 6 / R := by field_simp; ring

lemma bnd_HS (f : ℝ → ℂ) (hf1 : ∀ u, ‖f u‖ ≤ 1) {R : ℝ} (hR : 0 < R) {T : ℝ} (hT : 0 ≤ T)
    (y : ℝ) (hy : y ^ 2 = R ^ 2) :
    ‖∫ x : ℝ in (-R)..0, gT f T ((x : ℂ) + y * I) * KK R ((x : ℂ) + y * I) *
      cexp (((x : ℂ) + y * I) * T)‖ ≤ 2 / R := by
  have key : ∀ x ∈ Ι (-R) 0, ‖gT f T ((x : ℂ) + y * I) * KK R ((x : ℂ) + y * I) *
      cexp (((x : ℂ) + y * I) * T)‖ ≤ 2 / R ^ 2 := by
    intro x hx
    rw [uIoc_of_le (by linarith)] at hx
    have hre : ((x : ℂ) + y * I).re = x := by simp
    rw [norm_mul, norm_mul, norm_cexp_mul, hre]
    have h2 : ‖KK R ((x : ℂ) + y * I)‖ ≤ 2 * |x| / R ^ 2 := K_horiz hR x y hy
    rcases lt_or_eq_of_le hx.2 with hx0 | hx0
    · have h1 := Bminus f hf1 (z := (x : ℂ) + y * I) (by rw [hre]; exact hx0) hT
      rw [hre] at h1
      rw [abs_of_neg hx0] at h2
      calc ‖gT f T ((x : ℂ) + y * I)‖ * ‖KK R ((x : ℂ) + y * I)‖ * Real.exp (x * T)
          = (‖gT f T ((x : ℂ) + y * I)‖ * Real.exp (x * T)) * ‖KK R ((x : ℂ) + y * I)‖ := by ring
        _ ≤ (1 / (-x)) * (2 * (-x) / R ^ 2) :=
          mul_le_mul h1 h2 (norm_nonneg _) (le_of_lt (one_div_pos.2 (by linarith)))
        _ = 2 / R ^ 2 := by
          have : x ≠ 0 := by linarith
          field_simp
    · subst hx0
      rw [abs_zero, mul_zero, zero_div] at h2
      have : ‖KK R (((0 : ℝ) : ℂ) + y * I)‖ = 0 := le_antisymm h2 (norm_nonneg _)
      rw [this, mul_zero, zero_mul]
      positivity
  have := intervalIntegral.norm_integral_le_of_norm_le_const key
  rw [sub_neg_eq_add, zero_add, abs_of_pos hR] at this
  calc _ ≤ 2 / R ^ 2 * R := this
    _ = 2 / R := by field_simp

lemma bnd_VS (f : ℝ → ℂ) (hf1 : ∀ u, ‖f u‖ ≤ 1) {R : ℝ} (hR : 0 < R) {T : ℝ} (hT : 0 ≤ T) :
    ‖∫ y : ℝ in (-R)..R, gT f T (((-R : ℝ) : ℂ) + y * I) * KK R (((-R : ℝ) : ℂ) + y * I) *
      cexp ((((-R : ℝ) : ℂ) + y * I) * T)‖ ≤ 6 / R := by
  have key : ∀ y ∈ Ι (-R) R, ‖gT f T (((-R : ℝ) : ℂ) + y * I) * KK R (((-R : ℝ) : ℂ) + y * I) *
      cexp ((((-R : ℝ) : ℂ) + y * I) * T)‖ ≤ 3 / R ^ 2 := by
    intro y hy
    rw [uIoc_of_le (by linarith)] at hy
    have hy' : |y| ≤ R := abs_le.2 ⟨hy.1.le, hy.2⟩
    have hre : (((-R : ℝ) : ℂ) + y * I).re = -R := by simp
    rw [norm_mul, norm_mul, norm_cexp_mul, hre]
    have h1 := Bminus f hf1 (z := ((-R : ℝ) : ℂ) + y * I) (by rw [hre]; linarith) hT
    rw [hre, neg_neg] at h1
    have h2 : ‖KK R (((-R : ℝ) : ℂ) + y * I)‖ ≤ 3 / R :=
      K_vert hR (-R) y (by rw [abs_neg, abs_of_pos hR]) hy'
    calc ‖gT f T (((-R : ℝ) : ℂ) + y * I)‖ * ‖KK R (((-R : ℝ) : ℂ) + y * I)‖ * Real.exp (-R * T)
        = (‖gT f T (((-R : ℝ) : ℂ) + y * I)‖ * Real.exp (-R * T)) *
            ‖KK R (((-R : ℝ) : ℂ) + y * I)‖ := by ring
      _ ≤ (1 / R) * (3 / R) := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = 3 / R ^ 2 := by field_simp
  have := intervalIntegral.norm_integral_le_of_norm_le_const key
  rw [sub_neg_eq_add, abs_of_pos (by linarith : 0 < R + R)] at this
  calc _ ≤ 3 / R ^ 2 * (R + R) := this
    _ = 6 / R := by field_simp; ring

lemma KK_diff (R : ℝ) {z : ℂ} (hz : z ≠ 0) : DifferentiableAt ℂ (KK R) z := by
  unfold KK
  exact (differentiableAt_inv hz).add (differentiableAt_id.div_const _)

lemma tri (a b c d e g q : ℂ) :
    ‖(a - b + I * c) + q - (d - e - I * g)‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖q‖ + ‖d‖ + ‖e‖ + ‖g‖ := by
  have h1 := norm_sub_le (a - b + I * c + q) (d - e - I * g)
  have h2 := norm_add_le (a - b + I * c) q
  have h3 := norm_add_le (a - b) (I * c)
  have h4 := norm_sub_le a b
  have h5 := norm_sub_le (d - e) (I * g)
  have h6 := norm_sub_le d e
  rw [norm_mul, norm_I, one_mul] at h3 h5
  linarith

lemma assemble (hh A B : ℂ → ℂ) (R δ : ℝ) (c : ℂ) (hAB : ∀ z, hh z = A z - B z)
    (ih1 : IntervalIntegrable (fun x : ℝ => hh ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) volume (-δ) 0)
    (ih2 : IntervalIntegrable (fun x : ℝ => hh ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) volume 0 R)
    (ih3 : IntervalIntegrable (fun x : ℝ => hh ((x : ℂ) + (R : ℂ) * I)) volume (-δ) 0)
    (ih4 : IntervalIntegrable (fun x : ℝ => hh ((x : ℂ) + (R : ℂ) * I)) volume 0 R)
    (iA1 : IntervalIntegrable (fun x : ℝ => A ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) volume (-δ) 0)
    (iA2 : IntervalIntegrable (fun x : ℝ => A ((x : ℂ) + (R : ℂ) * I)) volume (-δ) 0)
    (iA3 : IntervalIntegrable (fun y : ℝ => A (((-δ : ℝ) : ℂ) + y * I)) volume (-R) R)
    (iB1 : IntervalIntegrable (fun x : ℝ => B ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) volume (-δ) 0)
    (iB2 : IntervalIntegrable (fun x : ℝ => B ((x : ℂ) + (R : ℂ) * I)) volume (-δ) 0)
    (iB3 : IntervalIntegrable (fun y : ℝ => B (((-δ : ℝ) : ℂ) + y * I)) volume (-R) R)
    (iB4 : IntervalIntegrable (fun x : ℝ => B ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) volume (-R) (-δ))
    (iB5 : IntervalIntegrable (fun x : ℝ => B ((x : ℂ) + (R : ℂ) * I)) volume (-R) (-δ))
    (hC : bd hh (-δ) R (-R) R = c) (hB0 : bd B (-R) (-δ) (-R) R = 0) :
    c = ((∫ x : ℝ in (0 : ℝ)..R, hh ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in (0 : ℝ)..R, hh ((x : ℂ) + (R : ℂ) * I)) +
          I * ∫ y : ℝ in (-R)..R, hh ((R : ℂ) + y * I)) +
        ((∫ x : ℝ in (-δ)..0, A ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in (-δ)..0, A ((x : ℂ) + (R : ℂ) * I)) -
          I * ∫ y : ℝ in (-R)..R, A (((-δ : ℝ) : ℂ) + y * I)) -
        ((∫ x : ℝ in (-R)..0, B ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in (-R)..0, B ((x : ℂ) + (R : ℂ) * I)) -
          I * ∫ y : ℝ in (-R)..R, B (((-R : ℝ) : ℂ) + y * I)) := by
  unfold bd at hC hB0
  simp only [smul_eq_mul] at hC hB0
  rw [← intervalIntegral.integral_add_adjacent_intervals ih1 ih2,
    ← intervalIntegral.integral_add_adjacent_intervals ih3 ih4] at hC
  have e1 : ∫ x : ℝ in (-δ)..0, hh ((x : ℂ) + ((-R : ℝ) : ℂ) * I) =
      (∫ x : ℝ in (-δ)..0, A ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
        ∫ x : ℝ in (-δ)..0, B ((x : ℂ) + ((-R : ℝ) : ℂ) * I) := by
    rw [← intervalIntegral.integral_sub iA1 iB1]
    congr 1
    funext x
    exact hAB _
  have e2 : ∫ x : ℝ in (-δ)..0, hh ((x : ℂ) + (R : ℂ) * I) =
      (∫ x : ℝ in (-δ)..0, A ((x : ℂ) + (R : ℂ) * I)) -
        ∫ x : ℝ in (-δ)..0, B ((x : ℂ) + (R : ℂ) * I) := by
    rw [← intervalIntegral.integral_sub iA2 iB2]
    congr 1
    funext x
    exact hAB _
  have e3 : ∫ y : ℝ in (-R)..R, hh (((-δ : ℝ) : ℂ) + y * I) =
      (∫ y : ℝ in (-R)..R, A (((-δ : ℝ) : ℂ) + y * I)) -
        ∫ y : ℝ in (-R)..R, B (((-δ : ℝ) : ℂ) + y * I) := by
    rw [← intervalIntegral.integral_sub iA3 iB3]
    congr 1
    funext x
    exact hAB _
  rw [e1, e2, e3] at hC
  rw [← intervalIntegral.integral_add_adjacent_intervals iB4 iB1,
    ← intervalIntegral.integral_add_adjacent_intervals iB5 iB2]
  linear_combination (-1 : ℂ) * hC + hB0

theorem newman (f : ℝ → ℂ) (hfm : Measurable f) (hf1 : ∀ u, ‖f u‖ ≤ 1) (G : ℂ → ℂ) (U : Set ℂ)
    (hU : IsOpen U) (hHalf : ∀ z : ℂ, 0 ≤ z.re → z ∈ U) (hG : DifferentiableOn ℂ G U)
    (hlap : ∀ z : ℂ, 0 < z.re → lap f z = G z) :
    Tendsto (fun T => gT f T 0) atTop (𝓝 (G 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set R : ℝ := 10 / ε with hRdef
  have hR : 0 < R := by positivity
  -- the strip
  obtain ⟨δ, hδ, hδR, hrect⟩ : ∃ δ : ℝ, 0 < δ ∧ δ < R ∧
      ∀ z : ℂ, -δ ≤ z.re → |z.im| ≤ R → z ∈ U := by
    have hS : IsCompact (Icc (0 : ℝ) 0 ×ℂ Icc (-R) R) := isCompact_Icc.reProdIm isCompact_Icc
    have hSU : Icc (0 : ℝ) 0 ×ℂ Icc (-R) R ⊆ U := fun z hz => hHalf z (by
      have := hz.1; simp at this; linarith)
    obtain ⟨δ0, hδ0, hth⟩ := hS.exists_cthickening_subset_open hU hSU
    refine ⟨min δ0 (R / 2), by positivity, by
      have := min_le_right δ0 (R / 2); linarith, fun z hz1 hz2 => ?_⟩
    rcases le_or_gt 0 z.re with h0 | h0
    · exact hHalf z h0
    · apply hth
      apply Metric.mem_cthickening_of_dist_le z ((z.im : ℂ) * I) δ0
      · simp only [mem_reProdIm, mul_re, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
          sub_self, mul_im, add_zero, mem_Icc, le_refl, and_self, true_and]
        exact abs_le.1 hz2
      · rw [dist_eq_norm]
        have : z - (z.im : ℂ) * I = (z.re : ℂ) := by
          apply Complex.ext <;> simp
        rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_neg h0]
        have := min_le_left δ0 (R / 2)
        linarith
  -- continuity facts
  have hGc : ∀ z ∈ U, ContinuousAt G z := fun z hz =>
    (hG.differentiableAt (hU.mem_nhds hz)).continuousAt
  have hKc : ∀ z : ℂ, z ≠ 0 → ContinuousAt (KK R) z := fun z hz => by
    unfold KK
    exact (continuousAt_inv₀ hz).add (continuousAt_id.div_const _)
  have hgTc : ∀ T z, ContinuousAt (gT f T) z := fun T z =>
    (gT_diff f hfm hf1 T z).continuousAt
  -- the main estimate for a fixed T ≥ 0
  set Q : ℝ → ℂ := fun T =>
    (∫ x : ℝ in (-δ)..0, G ((x : ℂ) + ((-R : ℝ) : ℂ) * I) * KK R ((x : ℂ) + ((-R : ℝ) : ℂ) * I) *
        cexp (((x : ℂ) + ((-R : ℝ) : ℂ) * I) * T)) -
    (∫ x : ℝ in (-δ)..0, G ((x : ℂ) + (R : ℂ) * I) * KK R ((x : ℂ) + (R : ℂ) * I) *
        cexp (((x : ℂ) + (R : ℂ) * I) * T)) -
    I * ∫ y : ℝ in (-R)..R, G (((-δ : ℝ) : ℂ) + y * I) * KK R (((-δ : ℝ) : ℂ) + y * I) *
        cexp ((((-δ : ℝ) : ℂ) + y * I) * T) with hQ
  have hmem : ∀ x y : ℝ, -δ ≤ x → |y| ≤ R → (x : ℂ) + y * I ∈ U := fun x y hx hy =>
    hrect _ (by simpa using hx) (by simpa using hy)
  have habs1 : |(-R)| ≤ R := by rw [abs_neg, abs_of_pos hR]
  have habs2 : |R| ≤ R := by rw [abs_of_pos hR]
  have hφ : ∀ z ∈ U, z ≠ 0 → ContinuousAt (fun z => G z * KK R z) z := fun z hz hz0 =>
    (hGc z hz).mul (hKc z hz0)
  have hKzero : ∀ y : ℝ, y ^ 2 = R ^ 2 → KK R (((0 : ℝ) : ℂ) + y * I) = 0 := by
    intro y hy
    have := K_horiz hR 0 y hy
    rw [abs_zero, mul_zero, zero_div] at this
    exact norm_le_zero_iff.1 this
  have hQlim : Tendsto Q atTop (𝓝 0) := by
    have t1 := dct_edge (fun z => G z * KK R z) (fun x : ℝ => (x : ℂ) + ((-R : ℝ) : ℂ) * I)
      (by fun_prop) (-δ) 0 (fun t ht => by
        rw [uIcc_of_le (by linarith)] at ht
        exact hφ _ (hmem t (-R) ht.1 habs1) (ne_zero_of_im (by linarith)))
      (fun t ht => by
        rw [uIcc_of_le (by linarith)] at ht
        simpa using ht.2)
      (fun t ht => by
        rw [uIcc_of_le (by linarith)] at ht
        rcases lt_or_eq_of_le ht.2 with h | h
        · left; simpa using h
        · right
          subst h
          show G _ * KK R (((0 : ℝ) : ℂ) + ((-R : ℝ) : ℂ) * I) = 0
          rw [hKzero (-R) (by ring), mul_zero])
    have t2 := dct_edge (fun z => G z * KK R z) (fun x : ℝ => (x : ℂ) + (R : ℂ) * I)
      (by fun_prop) (-δ) 0 (fun t ht => by
        rw [uIcc_of_le (by linarith)] at ht
        exact hφ _ (hmem t R ht.1 habs2) (ne_zero_of_im (by linarith)))
      (fun t ht => by
        rw [uIcc_of_le (by linarith)] at ht
        simpa using ht.2)
      (fun t ht => by
        rw [uIcc_of_le (by linarith)] at ht
        rcases lt_or_eq_of_le ht.2 with h | h
        · left; simpa using h
        · right
          subst h
          show G _ * KK R (((0 : ℝ) : ℂ) + (R : ℂ) * I) = 0
          rw [hKzero R rfl, mul_zero])
    have t3 := dct_edge (fun z => G z * KK R z) (fun y : ℝ => ((-δ : ℝ) : ℂ) + y * I)
      (by fun_prop) (-R) R (fun t ht => by
        rw [uIcc_of_le (by linarith)] at ht
        exact hφ _ (hmem (-δ) t le_rfl (abs_le.2 ht)) (ne_zero_of_re (by linarith)))
      (fun t ht => by simp; linarith)
      (fun t ht => by left; simp; linarith)
    have := (t1.sub t2).sub (t3.const_mul I)
    rw [mul_zero, sub_zero, sub_zero] at this
    exact this
  have hmain : ∀ T : ℝ, 0 ≤ T → 2 * Real.pi * ‖G 0 - gT f T 0‖ ≤ 20 / R + ‖Q T‖ := by
    intro T hT
    have hΦd : ∀ z ∈ [[-δ, R]] ×ℂ [[-R, R]],
        DifferentiableAt ℂ (fun z => (G z - gT f T z) * cexp (z * T)) z := by
      intro z hz
      rw [mem_reProdIm, uIcc_of_le (by linarith : -δ ≤ R), uIcc_of_le (by linarith : -R ≤ R)] at hz
      have hzU : z ∈ U := hrect z hz.1.1 (abs_le.2 hz.2)
      exact ((hG.differentiableAt (hU.mem_nhds hzU)).sub (gT_diff f hfm hf1 T z)).mul
        ((differentiableAt_id.mul_const _).cexp)
    have hC := bd_cauchy (fun z => (G z - gT f T z) * cexp (z * T)) R (a := -δ) (b := R)
      (c := -R) (d := R) (by linarith) hR (by linarith) hR hΦd
    have hΦ0 : (G 0 - gT f T 0) * cexp (0 * (T : ℂ)) = G 0 - gT f T 0 := by simp
    beta_reduce at hC
    rw [hΦ0] at hC
    have cB : ∀ z : ℂ, z ≠ 0 → ContinuousAt (fun z => gT f T z * KK R z * cexp (z * T)) z :=
      fun z hz => ((hgTc T z).mul (hKc z hz)).mul (by fun_prop)
    have cA : ∀ z ∈ U, z ≠ 0 → ContinuousAt (fun z => G z * KK R z * cexp (z * T)) z :=
      fun z hzU hz => ((hGc z hzU).mul (hKc z hz)).mul (by fun_prop)
    have chh : ∀ z ∈ U, z ≠ 0 → ContinuousAt
        (fun z => (G z - gT f T z) * cexp (z * T) * (z⁻¹ + z / R ^ 2)) z :=
      fun z hzU hz => (((hGc z hzU).sub (hgTc T z)).mul (by fun_prop)).mul
        ((continuousAt_inv₀ hz).add (continuousAt_id.div_const _))
    have hB0 : bd (fun z => gT f T z * KK R z * cexp (z * T)) (-R) (-δ) (-R) R = 0 := by
      apply bd_zero
      · intro z hz
        rw [mem_reProdIm, uIcc_of_le (by linarith : -R ≤ -δ)] at hz
        have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz; linarith [hz.1.2]
        exact (cB z hz0).continuousWithinAt
      · intro z _ hz0
        exact ((gT_diff f hfm hf1 T z).mul (KK_diff R hz0)).mul
          ((differentiableAt_id.mul_const _).cexp)
    have hmR : ∀ x : ℝ, x ∈ [[-δ, (0 : ℝ)]] → -δ ≤ x := fun x hx => by
      rw [uIcc_of_le (by linarith)] at hx; exact hx.1
    have hmR' : ∀ x : ℝ, x ∈ [[(0 : ℝ), R]] → -δ ≤ x := fun x hx => by
      rw [uIcc_of_le (by linarith)] at hx; linarith [hx.1]
    have hRne : (-R : ℝ) ≠ 0 := by linarith
    have hRne' : (R : ℝ) ≠ 0 := by linarith
    have hδne : (-δ : ℝ) ≠ 0 := by linarith
    have E := assemble (fun z => (G z - gT f T z) * cexp (z * T) * (z⁻¹ + z / R ^ 2))
      (fun z => G z * KK R z * cexp (z * T)) (fun z => gT f T z * KK R z * cexp (z * T)) R δ
      _ (fun z => by simp only [KK]; ring)
      (iiH _ _ _ _ fun x hx => chh _ (hmem x (-R) (hmR x hx) habs1) (ne_zero_of_im hRne))
      (iiH _ _ _ _ fun x hx => chh _ (hmem x (-R) (hmR' x hx) habs1) (ne_zero_of_im hRne))
      (iiH _ _ _ _ fun x hx => chh _ (hmem x R (hmR x hx) habs2) (ne_zero_of_im hRne'))
      (iiH _ _ _ _ fun x hx => chh _ (hmem x R (hmR' x hx) habs2) (ne_zero_of_im hRne'))
      (iiH _ _ _ _ fun x hx => cA _ (hmem x (-R) (hmR x hx) habs1) (ne_zero_of_im hRne))
      (iiH _ _ _ _ fun x hx => cA _ (hmem x R (hmR x hx) habs2) (ne_zero_of_im hRne'))
      (iiV _ _ _ _ fun y hy => cA _ (hmem (-δ) y le_rfl (by
        rw [uIcc_of_le (by linarith)] at hy; exact abs_le.2 hy)) (ne_zero_of_re hδne))
      (iiH _ _ _ _ fun x _ => cB _ (ne_zero_of_im hRne))
      (iiH _ _ _ _ fun x _ => cB _ (ne_zero_of_im hRne'))
      (iiV _ _ _ _ fun y _ => cB _ (ne_zero_of_re hδne))
      (iiH _ _ _ _ fun x _ => cB _ (ne_zero_of_im hRne))
      (iiH _ _ _ _ fun x _ => cB _ (ne_zero_of_im hRne'))
      hC hB0
    beta_reduce at E
    have b1 := bnd_HP f hfm hf1 G hlap hR T (-R) (by ring)
    have b2 := bnd_HP f hfm hf1 G hlap hR T R rfl
    have b3 := bnd_VP f hfm hf1 G hlap hR T
    have b4 := bnd_HS f hf1 hR hT (-R) (by ring)
    have b5 := bnd_HS f hf1 hR hT R rfl
    have b6 := bnd_VS f hf1 hR hT
    have hn := congrArg norm E
    have hn2 : ‖2 * (Real.pi : ℂ) * I * (G 0 - gT f T 0)‖ = 2 * Real.pi * ‖G 0 - gT f T 0‖ := by
      rw [norm_mul, norm_mul, norm_mul, norm_I, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos]
      norm_num
    rw [hn2] at hn
    rw [hn]
    refine le_trans (tri _ _ _ _ _ _ _) ?_
    rw [hQ]
    beta_reduce
    have : 20 / R = 2 / R + 2 / R + 6 / R + 2 / R + 2 / R + 6 / R := by ring
    rw [this]
    linarith
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.1 hQlim) (2 * ε) (by positivity)
  refine ⟨max N1 0, fun T hT => ?_⟩
  have hT0 : 0 ≤ T := le_trans (le_max_right _ _) hT
  have hQT : ‖Q T‖ < 2 * ε := by
    have := hN1 T (le_trans (le_max_left _ _) hT)
    rwa [dist_zero_right] at this
  have h20 : 20 / R = 2 * ε := by
    rw [hRdef]; field_simp; ring
  have := hmain T hT0
  rw [dist_eq_norm, norm_sub_rev]
  have hpi := Real.pi_gt_three
  nlinarith [norm_nonneg (G 0 - gT f T 0)]


/-! Elementary part: the Moebius prefix sums -/

noncomputable def mR (x : ℝ) : ℝ :=
  ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)

noncomputable def mC (x : ℝ) : ℂ :=
  ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℂ) / (d : ℂ)

lemma mC_eq (x : ℝ) : mC x = (mR x : ℂ) := by
  unfold mC mR
  push_cast
  rfl

lemma moebius_floor_sum (N : ℕ) (hN : 1 ≤ N) :
    ∑ d ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * ((N / d : ℕ) : ℝ) = 1 := by
  have h := ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum ArithmeticFunction.moebius N
  rw [ArithmeticFunction.moebius_mul_coe_zeta] at h
  have hI : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext d; simp only [Finset.mem_Icc, Finset.mem_Ioc]; lia
  have h1 : ∑ n ∈ Finset.Ioc 0 N, (1 : ArithmeticFunction ℤ) n = 1 := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro b _ hb
      simp [hb]
    · intro h1
      exact absurd (Finset.mem_Ioc.2 ⟨Nat.one_pos, hN⟩) h1
  rw [h1] at h
  rw [hI]
  have h' := congrArg (Int.cast : ℤ → ℝ) h.symm
  push_cast at h'
  exact h'

lemma mR_nat_bound (N : ℕ) :
    |∑ d ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ)| ≤ 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  set S := ∑ d ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) with hS
  set r : ℕ → ℝ := fun d => (N : ℝ) / d - ((N / d : ℕ) : ℝ) with hr
  have hNS : (N : ℝ) * S = 1 + ∑ d ∈ Finset.Icc 1 N,
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) * r d := by
    rw [← moebius_floor_sum N hN, hS, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hd0 : (d : ℝ) ≠ 0 := by
      have := (Finset.mem_Icc.1 hd).1
      exact_mod_cast (by lia : d ≠ 0)
    simp only [hr]
    field_simp
    ring
  have hr0 : ∀ d, 0 ≤ r d ∧ r d < 1 := by
    intro d
    simp only [hr]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    have h1 := Nat.floor_div_eq_div (K := ℝ) N d
    have hpos : 0 ≤ (N : ℝ) / d := by positivity
    constructor
    · rw [← h1]; linarith [Nat.floor_le hpos]
    · rw [← h1]; linarith [Nat.lt_floor_add_one ((N : ℝ) / d)]
  have hr1 : r 1 = 0 := by simp [hr]
  have hsum : |∑ d ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * r d| ≤ N - 1 := by
    calc |∑ d ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * r d|
        ≤ ∑ d ∈ Finset.Icc 1 N, |((ArithmeticFunction.moebius d : ℤ) : ℝ) * r d| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 N, (1 - if d = 1 then (1 : ℝ) else 0) := by
          apply Finset.sum_le_sum
          intro d _
          rw [abs_mul]
          have hm : |((ArithmeticFunction.moebius d : ℤ) : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one
          by_cases h : d = 1
          · subst h; rw [hr1]; simp
          · rw [if_neg h, abs_of_nonneg (hr0 d).1]
            have := (hr0 d).2
            nlinarith [abs_nonneg ((ArithmeticFunction.moebius d : ℤ) : ℝ), (hr0 d).1]
      _ = N - 1 := by
          rw [Finset.sum_sub_distrib, Finset.sum_ite_eq']
          simp only [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one, Finset.mem_Icc]
          rw [if_pos ⟨le_refl 1, hN⟩]
          push_cast
          ring
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have : |(N : ℝ) * S| ≤ N := by
    rw [hNS]
    calc |1 + ∑ d ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * r d|
        ≤ |(1 : ℝ)| + |∑ d ∈ Finset.Icc 1 N, ((ArithmeticFunction.moebius d : ℤ) : ℝ) * r d| :=
          abs_add_le _ _
      _ ≤ N := by rw [abs_one]; linarith
  rw [abs_mul, abs_of_pos hNpos] at this
  by_contra hc
  push Not at hc
  nlinarith

lemma mR_bound (x : ℝ) : |mR x| ≤ 1 := mR_nat_bound _

lemma mC_bound (x : ℝ) : ‖mC x‖ ≤ 1 := by
  rw [mC_eq, Complex.norm_real, Real.norm_eq_abs]
  exact mR_bound x

/-! The analytic function 1 / (z ζ(1+z)) -/

noncomputable def Hz (s : ℂ) : ℂ := Function.update (fun s => (s - 1) * riemannZeta s) 1 1 s

lemma Hz_eq {s : ℂ} (hs : s ≠ 1) : Hz s = (s - 1) * riemannZeta s := by
  unfold Hz
  rw [Function.update_of_ne hs]

lemma Hz_one : Hz 1 = 1 := by
  unfold Hz
  rw [Function.update_self]

lemma Hz_diff_ne {s : ℂ} (hs : s ≠ 1) : DifferentiableAt ℂ Hz s := by
  have h1 : DifferentiableAt ℂ (fun s => (s - 1) * riemannZeta s) s :=
    (differentiableAt_id.sub_const 1).mul (differentiableAt_riemannZeta hs)
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hs] with t ht
  exact Hz_eq ht

lemma Hz_diff : Differentiable ℂ Hz := by
  intro s
  rcases eq_or_ne s 1 with rfl | hs
  · refine (analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_).differentiableAt
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact Hz_diff_ne ht
    · show ContinuousAt (Function.update (fun s => (s - 1) * riemannZeta s) 1 1) 1
      rw [continuousAt_update_same]
      exact riemannZeta_residue_one
  · exact Hz_diff_ne hs

lemma Hz_ne {s : ℂ} (hs : 1 ≤ s.re) : Hz s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h1
  · rw [Hz_one]; exact one_ne_zero
  · rw [Hz_eq h1]
    exact mul_ne_zero (sub_ne_zero.2 h1) (riemannZeta_ne_zero_of_one_le_re hs)

noncomputable def Gz (z : ℂ) : ℂ := (Hz (1 + z))⁻¹

def Uz : Set ℂ := {z | Hz (1 + z) ≠ 0}

lemma Uz_open : IsOpen Uz :=
  isOpen_ne_fun (Hz_diff.continuous.comp (continuous_const.add continuous_id)) continuous_const

lemma Uz_half (z : ℂ) (hz : 0 ≤ z.re) : z ∈ Uz := by
  show Hz (1 + z) ≠ 0
  apply Hz_ne
  simp only [add_re, one_re]
  linarith

lemma Gz_diff : DifferentiableOn ℂ Gz Uz := by
  intro z hz
  apply DifferentiableAt.differentiableWithinAt
  unfold Gz
  exact ((Hz_diff (1 + z)).comp z (differentiableAt_id.const_add 1)).inv hz

lemma Gz_zero : Gz 0 = 1 := by
  unfold Gz
  rw [add_zero, Hz_one, inv_one]

/-! The Laplace transform -/

noncomputable def fM (u : ℝ) : ℂ := mC (Real.exp u)

lemma lap_eq_mellin (z : ℂ) :
    lap fM z = ∫ t in Ioi (1 : ℝ), mC t * (t : ℂ) ^ (-(z + 1)) := by
  unfold lap fM
  have h := integral_comp_exp_Ioi (fun t : ℝ => mC t * (t : ℂ) ^ (-(z + 1))) 0
  rw [Real.exp_zero] at h
  rw [← h]
  congr 1
  funext u
  rw [Complex.real_smul, Complex.ofReal_exp, cpow_def_of_ne_zero (Complex.exp_ne_zero _)]
  rw [← Complex.ofReal_exp, ← Complex.ofReal_log (Real.exp_pos u).le, Real.log_exp,
    Complex.ofReal_exp]
  rw [mul_left_comm, ← Complex.exp_add]
  congr 2
  ring

lemma lap_fM (z : ℂ) (hz : 0 < z.re) : lap fM z = Gz z := by
  set f' : ℕ → ℂ := fun k => ((ArithmeticFunction.moebius k : ℤ) : ℂ) / (k : ℂ) with hf'
  have hterm : LSeries.term f' z = LSeries.term (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ))
      (z + 1) := by
    funext n
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn, LSeries.term_of_ne_zero hn, hf']
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn
      rw [cpow_add _ _ hn', cpow_one, div_div, mul_comm]
  have hS : LSeriesSummable f' z := by
    unfold LSeriesSummable
    rw [hterm]
    exact ArithmeticFunction.LSeriesSummable_moebius_iff.2 (by simp; linarith)
  have hO : (fun n : ℕ => ∑ k ∈ Finset.Icc 1 n, f' k) =O[atTop] fun n : ℕ => (n : ℝ) ^ (0 : ℝ) := by
    refine Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall (fun n => ?_))
    rw [Real.rpow_zero, norm_one, mul_one]
    have := mC_bound (n : ℝ)
    unfold mC at this
    rwa [Nat.floor_natCast] at this
  have hL := LSeries_eq_mul_integral f' le_rfl hz hS hO
  have hL2 : LSeries f' z = LSeries (fun n => ((ArithmeticFunction.moebius n : ℤ) : ℂ)) (z + 1) := by
    unfold LSeries
    rw [hterm]
  have hz1 : 1 < (z + 1).re := by simp; linarith
  have hζ := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hz1
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hz1] at hζ
  rw [lap_eq_mellin]
  have hz0 : z ≠ 0 := fun h => by rw [h] at hz; simp at hz
  unfold Gz
  rw [Hz_eq (by intro h; apply hz0; linear_combination h), add_sub_cancel_left, add_comm 1 z]
  rw [hL2] at hL
  have hint : ∫ t in Ioi (1 : ℝ), mC t * (t : ℂ) ^ (-(z + 1)) =
      ∫ t in Ioi (1 : ℝ), (∑ k ∈ Finset.Icc 1 ⌊t⌋₊, f' k) * (t : ℂ) ^ (-(z + 1)) := rfl
  rw [hint]
  have hζ0 : riemannZeta (z + 1) ≠ 0 := by
    intro h; rw [h, zero_mul] at hζ; exact zero_ne_one hζ
  rw [mul_inv, ← div_eq_inv_mul]
  field_simp
  linear_combination hζ - riemannZeta (z + 1) * hL

/-! Glue -/

lemma fM_meas : Measurable fM := by
  show Measurable ((fun n : ℕ => ∑ d ∈ Finset.Icc 1 n,
    ((ArithmeticFunction.moebius d : ℤ) : ℂ) / (d : ℂ)) ∘ (fun u : ℝ => ⌊Real.exp u⌋₊))
  exact measurable_from_nat.comp (Nat.measurable_floor.comp Real.measurable_exp)

lemma ind_mono (a : ℝ) : Monotone (fun u : ℝ => if a ≤ u then (1 : ℝ) else 0) := by
  intro u v huv
  simp only
  by_cases h1 : a ≤ u
  · rw [if_pos h1, if_pos (h1.trans huv)]
  · rw [if_neg h1]
    split_ifs <;> norm_num

lemma ind_int (a T : ℝ) (ha : 0 ≤ a) (haT : a ≤ T) :
    ∫ u in (0 : ℝ)..T, (if a ≤ u then (1 : ℝ) else 0) = T - a := by
  rw [← intervalIntegral.integral_add_adjacent_intervals ((ind_mono a).intervalIntegrable)
    ((ind_mono a).intervalIntegrable)]
  have h1 : ∫ u in (0 : ℝ)..a, (if a ≤ u then (1 : ℝ) else 0) = ∫ u in (0 : ℝ)..a, (0 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 (Real.volume_singleton (a := a))] with u hu hmem
    rw [uIoc_of_le ha] at hmem
    have : u < a := lt_of_le_of_ne hmem.2 (by simpa using hu)
    rw [if_neg (not_le.2 this)]
  have h2 : ∫ u in a..T, (if a ≤ u then (1 : ℝ) else 0) = ∫ u in a..T, (1 : ℝ) := by
    apply intervalIntegral.integral_congr_ae
    refine Eventually.of_forall (fun u hmem => ?_)
    rw [uIoc_of_le haT] at hmem
    rw [if_pos hmem.1.le]
  rw [h1, h2]
  simp

lemma integral_mR (T : ℝ) (hT : 0 ≤ T) :
    ∫ u in (0 : ℝ)..T, mR (Real.exp u) = ∑ d ∈ Finset.Icc 1 ⌊Real.exp T⌋₊,
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) * Real.log (Real.exp T / d) := by
  set N := ⌊Real.exp T⌋₊ with hN
  have hpt : EqOn (fun u => mR (Real.exp u)) (fun u => ∑ d ∈ Finset.Icc 1 N,
      ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) *
        (if Real.log d ≤ u then (1 : ℝ) else 0)) [[0, T]] := by
    intro u hu
    rw [uIcc_of_le hT] at hu
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    unfold mR
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_Icc, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩
      have hd : (0 : ℝ) < d := by exact_mod_cast h1
      have h3 : (d : ℝ) ≤ Real.exp u := (Nat.le_floor_iff (Real.exp_pos u).le).1 h2
      refine ⟨⟨h1, ?_⟩, ?_⟩
      · exact h2.trans (Nat.floor_le_floor (Real.exp_le_exp.2 hu.2))
      · exact (Real.log_le_iff_le_exp hd).2 h3
    · rintro ⟨⟨h1, _⟩, h3⟩
      have hd : (0 : ℝ) < d := by exact_mod_cast h1
      refine ⟨h1, ?_⟩
      exact (Nat.le_floor_iff (Real.exp_pos u).le).2 ((Real.log_le_iff_le_exp hd).1 h3)
  rw [intervalIntegral.integral_congr hpt, intervalIntegral.integral_finsetSum]
  · apply Finset.sum_congr rfl
    intro d hd
    have h1 := (Finset.mem_Icc.1 hd).1
    have h2 := (Finset.mem_Icc.1 hd).2
    have hd0 : (0 : ℝ) < d := by exact_mod_cast h1
    rw [intervalIntegral.integral_const_mul, ind_int _ _ (Real.log_nonneg (by exact_mod_cast h1))]
    · rw [Real.log_div (Real.exp_pos T).ne' hd0.ne', Real.log_exp]
    · have : (d : ℝ) ≤ Real.exp T := (Nat.le_floor_iff (Real.exp_pos T).le).1 h2
      exact (Real.log_le_iff_le_exp hd0).2 this
  · intro d _
    exact ((ind_mono _).intervalIntegrable).const_mul _

end OMA.Aux260235

open OMA.Aux260235 in
theorem OMA.Aux260235.mo260235_main : Filter.Tendsto (fun x : ℝ => ∑ d ∈ Finset.Icc 1 ⌊x⌋₊, ((ArithmeticFunction.moebius d : ℤ) : ℝ) / (d : ℝ) * Real.log (x / (d : ℝ))) Filter.atTop (nhds 1) := by
  have hN := newman fM fM_meas (fun u => mC_bound _) Gz Uz Uz_open Uz_half Gz_diff
    (fun z hz => lap_fM z hz)
  rw [Gz_zero] at hN
  have hre := ((Complex.continuous_re.tendsto 1).comp hN).comp Real.tendsto_log_atTop
  rw [Complex.one_re] at hre
  refine hre.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with x hx
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx.le
  have e1 : gT fM (Real.log x) 0 = ((∫ u in (0 : ℝ)..Real.log x, mR (Real.exp u) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_ofReal]
    unfold gT
    apply intervalIntegral.integral_congr
    intro u _
    simp [fM, mC_eq]
  simp only [Function.comp_apply]
  rw [e1, Complex.ofReal_re, integral_mR _ hlog, Real.exp_log (by linarith)]
end

-- Bootstrap section (new work, @vcheckk): 2-step Dirichlet hyperbola bootstrap
section

open Filter Topology Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace OMA.E30_H1_Bootstrap

-- Exact arithmetic identity: (mu * Lambda) n = -(mu n : R) * log n
lemma moebius_mul_vonMangoldt (n : ℕ) :
    ((μ : ArithmeticFunction ℝ) * vonMangoldt) n = -((μ n : ℝ) * Real.log n) := by
  let g : ArithmeticFunction ℝ := ⟨fun k => -((μ k : ℝ) * Real.log k), by simp⟩
  have hg : ((zeta : ArithmeticFunction ℝ) * g) = vonMangoldt := by
    ext m
    rw [ArithmeticFunction.mul_apply]
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    rcases eq_or_ne m 1 with rfl | hm1
    · simp [g]
    · have hlog : ((μ : ArithmeticFunction ℝ) * ArithmeticFunction.log) m = vonMangoldt m := by
        rw [← zeta_mul_vonMangoldt, ← mul_assoc, coe_moebius_mul_coe_zeta, one_mul]
      rw [← hlog, ArithmeticFunction.mul_apply]
      have h0 : ∑ d ∈ m.divisors, (μ d : ℝ) = 0 := by
        have h1 := congrArg (fun f : ArithmeticFunction ℝ => f m)
          (coe_moebius_mul_coe_zeta (R := ℝ))
        rw [ArithmeticFunction.mul_apply] at h1
        have h2 : (1 : ArithmeticFunction ℝ) m = 0 := by simp [hm1]
        rw [h2] at h1
        rw [Nat.sum_divisorsAntidiagonal (f := fun d e => ((μ : ArithmeticFunction ℝ) d) * ((zeta : ArithmeticFunction ℝ) e))] at h1
        refine Eq.trans ?_ h1
        refine Finset.sum_congr rfl fun d hd => ?_
        have hq0 : m / d ≠ 0 := Nat.div_ne_zero_iff.mpr
          ⟨(Nat.pos_of_mem_divisors hd).ne', Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) (Nat.dvd_of_mem_divisors hd)⟩
        simp [hq0]
      have hsum : ∑ x ∈ m.divisorsAntidiagonal, ((μ : ArithmeticFunction ℝ) x.1) * ArithmeticFunction.log x.2 =
          ∑ d ∈ m.divisors, (μ d : ℝ) * (Real.log m - Real.log d) := by
        rw [Nat.sum_divisorsAntidiagonal (f := fun d e => ((μ : ArithmeticFunction ℝ) d) * ArithmeticFunction.log e)]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
        have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
        have hm0' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
        rw [ArithmeticFunction.log_apply, Nat.cast_div hd_dvd hd0, Real.log_div hm0' hd0]
        rfl
      rw [hsum]
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h0, zero_mul, zero_sub]
      rw [Nat.sum_divisorsAntidiagonal' (f := fun d e => (zeta : ArithmeticFunction ℝ) d * g e)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd_dvd : d ∣ m := Nat.dvd_of_mem_divisors hd
      have hq0 : m / d ≠ 0 := Nat.div_ne_zero_iff.mpr
        ⟨(Nat.pos_of_mem_divisors hd).ne', Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hd_dvd⟩
      simp [hq0, g]
  have hmul : ((μ : ArithmeticFunction ℝ) * vonMangoldt) = g := by
    rw [← hg, ← mul_assoc, coe_moebius_mul_coe_zeta, one_mul]
  exact congrArg (fun f : ArithmeticFunction ℝ => f n) hmul

-- Exact hyperbola split for any functions a, b : N -> R and Y >= 1
lemma hyperbola_split (a b : ℕ → ℝ) (U Y : ℕ) (hY : 1 ≤ Y) :
    ∑ n ∈ Ioc 0 U, ∑ x ∈ n.divisorsAntidiagonal, a x.1 * b x.2 =
      ∑ d ∈ Ioc 0 (U / Y), a d * (∑ k ∈ Ioc 0 (U / d), b k) +
      ∑ k ∈ Ico 1 Y, b k * (∑ d ∈ Ioc (U / Y) (U / k), a d) := by
  have hLHS : ∑ n ∈ Ioc 0 U, ∑ x ∈ n.divisorsAntidiagonal, a x.1 * b x.2 =
      ∑ d ∈ Ioc 0 U, a d * (∑ k ∈ Ioc 0 (U / d), b k) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij' (fun p _ => ⟨p.2.1, p.2.2⟩) (fun q _ => ⟨q.1 * q.2, (q.1, q.2)⟩) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨n, d, k⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisorsAntidiagonal] at hp ⊢
      rcases hp with ⟨⟨hn0, hnU⟩, rfl, hne⟩
      have hd0 : 0 < d := Nat.pos_of_ne_zero (left_ne_zero_of_mul hne)
      have hk0 : 0 < k := Nat.pos_of_ne_zero (right_ne_zero_of_mul hne)
      exact ⟨⟨hd0, (Nat.le_mul_of_pos_right d hk0).trans hnU⟩, hk0, (Nat.le_div_iff_mul_le hd0).2 (by rwa [mul_comm])⟩
    · rintro ⟨d, k⟩ hq
      simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisorsAntidiagonal] at hq ⊢
      have hdk : d * k ≤ U := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hq.1.1).1 hq.2.2
      exact ⟨⟨Nat.mul_pos hq.1.1 hq.2.1, hdk⟩, trivial, (Nat.mul_pos hq.1.1 hq.2.1).ne'⟩
    · rintro ⟨n, d, k⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisorsAntidiagonal] at hp
      exact congrArg (fun m => (⟨m, (d, k)⟩ : Σ _ : ℕ, ℕ × ℕ)) hp.2.1
    · rintro ⟨d, k⟩ _; rfl
    · rintro ⟨n, d, k⟩ _; rfl
  rw [hLHS]
  set D := U / Y with hD_def
  have hDU : D ≤ U := Nat.div_le_self U Y
  have hD0 : 0 ≤ D := Nat.zero_le D
  have hsplit : Ioc 0 U = Ioc 0 D ∪ Ioc D U := by
    ext d; simp only [Finset.mem_union, Finset.mem_Ioc]
    constructor
    · rintro ⟨hd0, hdU⟩
      rcases le_or_gt d D with h | h
      · exact Or.inl ⟨hd0, h⟩
      · exact Or.inr ⟨h, hdU⟩
    · rintro (⟨hd0, hdD⟩ | ⟨hdD, hdU⟩)
      · exact ⟨hd0, hdD.trans hDU⟩
      · exact ⟨lt_of_le_of_lt hD0 hdD, hdU⟩
  have hdisj : Disjoint (Ioc 0 D) (Ioc D U) := by
    rw [Finset.disjoint_left]; intro d h1 h2; simp only [Finset.mem_Ioc] at h1 h2; exact absurd h1.2 (not_le.mpr h2.1)
  rw [hsplit, Finset.sum_union hdisj]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun p _ => ⟨p.2, p.1⟩) (fun q _ => ⟨q.2, q.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d, k⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Ico] at hp ⊢
    rcases hp with ⟨⟨hdD, hdU⟩, hk0, hkd⟩
    have hd0 : 0 < d := lt_of_le_of_lt hD0 hdD
    have hdk : d * k ≤ U := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd0).1 hkd
    have hkY : k < Y := by
      by_contra hge
      push Not at hge
      have h1 : (D + 1) * Y ≤ d * k := Nat.mul_le_mul (Nat.succ_le_of_lt hdD) hge
      have h2 : U < (D + 1) * Y := by
        rw [hD_def]
        have := Nat.lt_div_mul_add (a := U) (b := Y) (by omega)
        linarith
      exact not_lt_of_ge (h1.trans hdk) h2
    exact ⟨⟨hk0, hkY⟩, hdD, (Nat.le_div_iff_mul_le hk0).2 hdk⟩
  · rintro ⟨k, d⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_Ioc, Finset.mem_Ico] at hq ⊢
    rcases hq with ⟨⟨hk1, hkY⟩, hdD, hdk⟩
    have hk0 : 0 < k := by omega
    have hmul : d * k ≤ U := (Nat.le_div_iff_mul_le hk0).1 hdk
    have hd0 : 0 < d := lt_of_le_of_lt hD0 hdD
    exact ⟨⟨hdD, (Nat.le_mul_of_pos_right d hk0).trans hmul⟩, hk0, (Nat.le_div_iff_mul_le hd0).2 (by rwa [mul_comm])⟩
  · rintro ⟨d, k⟩ _; rfl
  · rintro ⟨k, d⟩ _; rfl
  · rintro ⟨d, k⟩ _; exact mul_comm _ _

-- Harmonic sum upper bound: sum_{d in Ioc 0 D} 1/d <= log D + 1 for D >= 1
lemma harmonic_le_log_add_one (D : ℕ) (hD : 1 ≤ D) :
    ∑ d ∈ Ioc 0 D, (1 : ℝ) / d ≤ Real.log D + 1 := by
  induction D with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hsplit : Ioc 0 (m + 1) = insert (m + 1) (Ioc 0 m) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have hlog_step : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm1
        have hm1pos : (0 : ℝ) < (m + 1 : ℕ) := by positivity
        have h := Real.one_sub_inv_le_log_of_pos (div_pos hm1pos hmpos)
        rw [Real.log_div hm1pos.ne' hmpos.ne'] at h
        have heq : 1 - (((m + 1 : ℕ) : ℝ) / (m : ℝ))⁻¹ = 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      linarith [ih hm1]

-- Abel summation by parts on Ioc 0 N
lemma abel_sum_div (a : ℕ → ℝ) (N : ℕ) (hN : 1 ≤ N) :
    ∑ k ∈ Ioc 0 N, a k / (k : ℝ) =
      (∑ j ∈ Ioc 0 N, a j) / (N : ℝ) +
      ∑ k ∈ Ico 1 N, (∑ j ∈ Ioc 0 k, a j) / ((k : ℝ) * ((k : ℝ) + 1)) := by
  induction N with
  | zero => omega
  | succ m ih =>
    rcases eq_or_ne m 0 with rfl | hm0
    · simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
      have hIoc : Ioc 0 (m + 1) = insert (m + 1) (Ioc 0 m) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      have hIco : Ico 1 (m + 1) = insert m (Ico 1 m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp), ih hm1, Finset.sum_insert (by simp),
          hIco, Finset.sum_insert (by simp)]
      have hmpos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
      have hm1pos : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp
      ring

-- MVT telescoping bound: for k >= 3, 4 / (k * (log k)^5) <= 1/(log (k-1))^4 - 1/(log k)^4
lemma inv_mul_log_pow_five_le_diff (k : ℕ) (hk : 3 ≤ k) :
    (4 : ℝ) / ((k : ℝ) * (Real.log k) ^ 5) ≤
      1 / (Real.log ((k - 1 : ℕ) : ℝ)) ^ 4 - 1 / (Real.log k) ^ 4 := by
  have hk1_ge2 : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ k - 1)
  have hlt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : k - 1 < k)
  let g : ℝ → ℝ := fun x => ((Real.log x) ^ 4)⁻¹
  have hg_deriv : ∀ x ∈ Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ),
      HasDerivAt g (-4 / (x * (Real.log x) ^ 5)) x := by
    intro x hx
    have hx_gt1 : 1 < x := by linarith [hx.1]
    have hx_pos : 0 < x := by linarith
    have hlog_pos : 0 < Real.log x := Real.log_pos hx_gt1
    have h1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx_pos.ne'
    have h2 : HasDerivAt (fun y => (Real.log y) ^ 4) (4 * (Real.log x) ^ 3 * x⁻¹) x := by
      have := h1.pow 4
      refine this.congr_deriv ?_
      ring
    have h3 : HasDerivAt g (-(4 * (Real.log x) ^ 3 * x⁻¹) / ((Real.log x) ^ 4) ^ 2) x :=
      h2.inv (pow_ne_zero 4 hlog_pos.ne')
    refine h3.congr_deriv ?_
    have hne : Real.log x ≠ 0 := hlog_pos.ne'
    have hxne : x ≠ 0 := hx_pos.ne'
    field_simp
  have hcont : ContinuousOn g (Set.Icc ((k - 1 : ℕ) : ℝ) (k : ℝ)) :=
    fun x hx => (hg_deriv x hx).continuousAt.continuousWithinAt
  have hdiff : ∀ x ∈ Set.Ioo ((k - 1 : ℕ) : ℝ) (k : ℝ),
      HasDerivAt g (-4 / (x * (Real.log x) ^ 5)) x :=
    fun x hx => hg_deriv x ⟨hx.1.le, hx.2.le⟩
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ := exists_hasDerivAt_eq_slope g (fun x => -4 / (x * (Real.log x) ^ 5))
    hlt hcont hdiff
  have hsub : (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 := by
    have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    linarith
  rw [hsub, div_one] at hξ_eq
  have hξ_pos : 0 < ξ := by linarith [hξ_mem.1]
  have hξ_gt1 : 1 < ξ := by linarith [hξ_mem.1]
  have hlogξ_pos : 0 < Real.log ξ := Real.log_pos hξ_gt1
  have hlogk_pos : 0 < Real.log k := Real.log_pos (by linarith)
  have hlog_le : Real.log ξ ≤ Real.log k := Real.log_le_log hξ_pos hξ_mem.2.le
  have hdenom : ξ * (Real.log ξ) ^ 5 ≤ (k : ℝ) * (Real.log k) ^ 5 := by
    have hpow : (Real.log ξ) ^ 5 ≤ (Real.log k) ^ 5 := pow_le_pow_left₀ hlogξ_pos.le hlog_le 5
    exact mul_le_mul hξ_mem.2.le hpow (by positivity) (by positivity)
  have hdiv : (4 : ℝ) / ((k : ℝ) * (Real.log k) ^ 5) ≤ 4 / (ξ * (Real.log ξ) ^ 5) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) hdenom
  have hgk : g (k : ℝ) = 1 / (Real.log k) ^ 4 := by simp only [g, one_div]
  have hgk1 : g ((k - 1 : ℕ) : ℝ) = 1 / (Real.log ((k - 1 : ℕ) : ℝ)) ^ 4 := by simp only [g, one_div]
  rw [hgk, hgk1] at hξ_eq
  have hneg : 4 / (ξ * (Real.log ξ) ^ 5) = 1 / (Real.log ((k - 1 : ℕ) : ℝ)) ^ 4 - 1 / (Real.log k) ^ 4 := by
    have : -(4 / (ξ * (Real.log ξ) ^ 5)) = -4 / (ξ * (Real.log ξ) ^ 5) := by ring
    linarith
  linarith

-- Strong PNT implies |psi(n) - n| <= C1 * n / (log n)^5 for all n >= 2
lemma psi_err_pow_five
    (h_pnt : ∃ c > 0, Asymptotics.IsBigO Filter.atTop (Chebyshev.psi - id)
      (fun x : ℝ => x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2)))) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ n : ℕ, 2 ≤ n →
      |Chebyshev.psi (n : ℝ) - (n : ℝ)| ≤ C₁ * (n : ℝ) / (Real.log n) ^ 5 := by
  obtain ⟨c, hc, hbigO⟩ := h_pnt
  rw [Asymptotics.isBigO_iff] at hbigO
  obtain ⟨M, hM_ev⟩ := hbigO
  have hdecay : Tendsto (fun x : ℝ => (Real.log x) ^ 5 * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun u : ℝ => u ^ 10 * Real.exp (-u)) atTop (𝓝 0) :=
      Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 10
    have h2 : Tendsto (fun x : ℝ => c * Real.sqrt (Real.log x)) atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop hc
    have h3 := (h1.comp h2).div_const (c ^ 10)
    rw [zero_div] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    simp only [Function.comp_apply]
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx
    have hsqrt : (Real.log x) ^ ((1 : ℝ) / 2) = Real.sqrt (Real.log x) := (Real.sqrt_eq_rpow _).symm
    rw [hsqrt]
    have hpow : (c * Real.sqrt (Real.log x)) ^ 10 = c ^ 10 * (Real.log x) ^ 5 := by
      have hs10 : (Real.sqrt (Real.log x)) ^ 10 = (Real.log x) ^ 5 := by
        rw [show (10 : ℕ) = 2 * 5 by rfl, pow_mul, Real.sq_sqrt hlog_nn]
      rw [mul_pow, hs10]
    rw [hpow]
    have hc10 : c ^ 10 ≠ 0 := pow_ne_zero 10 hc.ne'
    have hneg : -(c * Real.sqrt (Real.log x)) = -c * Real.sqrt (Real.log x) := by ring
    rw [hneg]
    field_simp
  have hsmall : ∀ᶠ x : ℝ in atTop,
      M * ((Real.log x) ^ 5 * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2))) ≤ 1 := by
    have h0 : Tendsto (fun x : ℝ => M * ((Real.log x) ^ 5 * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2))))
        atTop (𝓝 0) := by
      simpa using hdecay.const_mul M
    exact h0.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hcomb : ∀ᶠ x : ℝ in atTop,
      |Chebyshev.psi x - x| ≤ x / (Real.log x) ^ 5 := by
    filter_upwards [hM_ev, hsmall, eventually_gt_atTop (1 : ℝ)] with x hMx hsx hx1
    have hlog_pos : 0 < Real.log x := Real.log_pos hx1
    have hx_pos : 0 < x := by linarith
    simp only [Pi.sub_apply, id_eq, Real.norm_eq_abs] at hMx
    rw [abs_of_pos (mul_pos hx_pos (Real.exp_pos _))] at hMx
    rw [le_div_iff₀ (pow_pos hlog_pos 5)]
    calc |Chebyshev.psi x - x| * (Real.log x) ^ 5
        ≤ (M * (x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2)))) * (Real.log x) ^ 5 :=
          mul_le_mul_of_nonneg_right hMx (by positivity)
      _ = x * (M * ((Real.log x) ^ 5 * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2)))) := by ring
      _ ≤ x * 1 := mul_le_mul_of_nonneg_left hsx hx_pos.le
      _ = x := mul_one x
  rw [Filter.eventually_atTop] at hcomb
  obtain ⟨X₀, hX₀⟩ := hcomb
  set N₀ := max 2 (⌈X₀⌉₊ + 1)
  let B := ∑ n ∈ Ico 2 N₀, |Chebyshev.psi (n : ℝ) - (n : ℝ)| * (Real.log n) ^ 5 / (n : ℝ)
  refine ⟨max 1 B, by positivity, ?_⟩
  intro n hn
  by_cases hlt : n < N₀
  · have hmem : n ∈ Ico 2 N₀ := Finset.mem_Ico.mpr ⟨hn, hlt⟩
    have hterm : |Chebyshev.psi (n : ℝ) - (n : ℝ)| * (Real.log n) ^ 5 / (n : ℝ) ≤ B :=
      Finset.single_le_sum (f := fun k : ℕ => |Chebyshev.psi (k : ℝ) - (k : ℝ)| * (Real.log k) ^ 5 / (k : ℝ))
        (fun k hk => by
          have hk2 : 2 ≤ k := (Finset.mem_Ico.mp hk).1
          have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
          positivity) hmem
    have hle : |Chebyshev.psi (n : ℝ) - (n : ℝ)| * (Real.log n) ^ 5 / (n : ℝ) ≤ max 1 B :=
      hterm.trans (le_max_right 1 B)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    rw [div_le_iff₀ hn_pos] at hle
    rw [le_div_iff₀ (pow_pos hlog_pos 5)]
    linarith
  · push Not at hlt
    have hXn : X₀ ≤ (n : ℝ) := by
      have : (⌈X₀⌉₊ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : ⌈X₀⌉₊ ≤ n)
      exact (Nat.le_ceil X₀).trans this
    have h1 := hX₀ n hXn
    have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    have hpos : 0 ≤ (n : ℝ) / (Real.log n) ^ 5 := by positivity
    calc |Chebyshev.psi (n : ℝ) - (n : ℝ)|
        ≤ 1 * ((n : ℝ) / (Real.log n) ^ 5) := by simpa using h1
      _ ≤ max 1 B * ((n : ℝ) / (Real.log n) ^ 5) :=
          mul_le_mul_of_nonneg_right (le_max_left 1 B) hpos
      _ = max 1 B * (n : ℝ) / (Real.log n) ^ 5 := by ring

-- Construct C_inf and prove |F(N)| <= C2 / (log N)^4 for all N >= 3
lemma exists_c_inf_and_F_bound
    (h_psi : ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ n : ℕ, 2 ≤ n →
      |Chebyshev.psi (n : ℝ) - (n : ℝ)| ≤ C₁ * (n : ℝ) / (Real.log n) ^ 5) :
    ∃ (C_inf C₂ : ℝ), 0 < C₂ ∧
      (∀ N : ℕ, 3 ≤ N →
        |(∑ k ∈ Ioc 0 N, (vonMangoldt k - 1 - if k = 1 then C_inf else 0) / (k : ℝ))|
          ≤ C₂ / (Real.log N) ^ 4) := by
  obtain ⟨C₁, hC₁, hpsi⟩ := h_psi
  let A : ℕ → ℝ := fun n => ∑ j ∈ Ioc 0 n, (vonMangoldt j - 1)
  have hA_eq : ∀ n : ℕ, A n = Chebyshev.psi (n : ℝ) - (n : ℝ) := by
    intro n
    simp only [A, Finset.sum_sub_distrib, Finset.sum_const, Nat.card_Ioc, Nat.sub_zero,
      nsmul_eq_mul, mul_one]
    congr 1
    rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
    have hI : Ioc 0 n = Icc 1 n := by ext x; simp only [mem_Ioc, mem_Icc]; omega
    rw [hI]
    have h0 : Icc 0 n = insert 0 (Icc 1 n) := by ext x; simp only [mem_Icc, mem_insert]; omega
    rw [h0, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  let t : ℕ → ℝ := fun k => if 1 ≤ k then A k / ((k : ℝ) * ((k : ℝ) + 1)) else 0
  have ht_bound : ∀ k : ℕ, 3 ≤ k →
      |t k| ≤ (C₁ / 4) * (1 / (Real.log ((k - 1 : ℕ) : ℝ)) ^ 4 - 1 / (Real.log k) ^ 4) := by
    intro k hk
    have hk1 : 1 ≤ k := by omega
    have hk2 : 2 ≤ k := by omega
    simp only [t, if_pos hk1, abs_div, hA_eq]
    have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
    have hden : 0 < (k : ℝ) * ((k : ℝ) + 1) := by positivity
    rw [abs_of_pos hden]
    have hlog_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
    have h1 : |Chebyshev.psi (k : ℝ) - (k : ℝ)| / ((k : ℝ) * ((k : ℝ) + 1)) ≤
        C₁ / ((k : ℝ) * (Real.log k) ^ 5) := by
      have hle := hpsi k hk2
      have hkk : (k : ℝ) * (k : ℝ) ≤ (k : ℝ) * ((k : ℝ) + 1) := by nlinarith
      calc |Chebyshev.psi (k : ℝ) - (k : ℝ)| / ((k : ℝ) * ((k : ℝ) + 1))
          ≤ (C₁ * (k : ℝ) / (Real.log k) ^ 5) / ((k : ℝ) * ((k : ℝ) + 1)) :=
            div_le_div_of_nonneg_right hle hden.le
        _ ≤ (C₁ * (k : ℝ) / (Real.log k) ^ 5) / ((k : ℝ) * (k : ℝ)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hkk
        _ = C₁ / ((k : ℝ) * (Real.log k) ^ 5) := by field_simp
    have h2 := inv_mul_log_pow_five_le_diff k hk
    calc |Chebyshev.psi (k : ℝ) - (k : ℝ)| / ((k : ℝ) * ((k : ℝ) + 1))
        ≤ C₁ / ((k : ℝ) * (Real.log k) ^ 5) := h1
      _ = (C₁ / 4) * (4 / ((k : ℝ) * (Real.log k) ^ 5)) := by ring
      _ ≤ (C₁ / 4) * (1 / (Real.log ((k - 1 : ℕ) : ℝ)) ^ 4 - 1 / (Real.log k) ^ 4) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
  have htel : ∀ a b : ℕ, 3 ≤ a → a ≤ b →
      ∑ k ∈ Ico a b, (1 / (Real.log ((k - 1 : ℕ) : ℝ)) ^ 4 - 1 / (Real.log k) ^ 4) ≤
        1 / (Real.log ((a - 1 : ℕ) : ℝ)) ^ 4 := by
    intro a b ha hab
    have hsum : ∑ k ∈ Ico a b, (1 / (Real.log ((k - 1 : ℕ) : ℝ)) ^ 4 - 1 / (Real.log k) ^ 4) =
        if a = b then 0 else 1 / (Real.log ((a - 1 : ℕ) : ℝ)) ^ 4 - 1 / (Real.log ((b - 1 : ℕ) : ℝ)) ^ 4 := by
      induction b with
      | zero => omega
      | succ m ih =>
        by_cases h : a = m + 1
        · subst h; simp
        · have ham : a ≤ m := by omega
          have hIco : Ico a (m + 1) = insert m (Ico a m) := by
            ext x; simp only [mem_Ico, mem_insert]; omega
          rw [hIco, Finset.sum_insert (by simp), ih ham]
          by_cases ham' : a = m
          · subst ham'
            simp only [↓reduceIte, add_zero, h, add_tsub_cancel_right]
          · simp only [ham', ↓reduceIte, h, add_tsub_cancel_right]
            ring
    rw [hsum]
    split_ifs with h
    · positivity
    · have hb_ge2 : (2 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ b - 1)
      have : 0 ≤ 1 / (Real.log ((b - 1 : ℕ) : ℝ)) ^ 4 := by positivity
      linarith
  have hsumm_norm : Summable (fun k => ‖t k‖) := by
    refine summable_of_sum_range_le (c := (∑ k ∈ Finset.range 3, ‖t k‖) + (C₁ / 4) * (1 / (Real.log 2) ^ 4))
      (fun k => norm_nonneg _) ?_
    intro n
    by_cases hn3 : n ≤ 3
    · have hsub : Finset.range n ⊆ Finset.range 3 := Finset.range_mono hn3
      have h1 : ∑ k ∈ Finset.range n, ‖t k‖ ≤ ∑ k ∈ Finset.range 3, ‖t k‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      linarith [show 0 ≤ (C₁ / 4) * (1 / (Real.log 2) ^ 4) by positivity]
    · push Not at hn3
      have hsplit : Finset.range n = Finset.range 3 ∪ Ico 3 n := by
        ext x; simp only [mem_range, mem_union, mem_Ico]; omega
      have hdisj : Disjoint (Finset.range 3) (Ico 3 n) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [mem_range, mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
      have htail : ∑ k ∈ Ico 3 n, ‖t k‖ ≤ (C₁ / 4) * (1 / (Real.log 2) ^ 4) := by
        calc ∑ k ∈ Ico 3 n, ‖t k‖
            ≤ ∑ k ∈ Ico 3 n, (C₁ / 4) * (1 / (Real.log ((k - 1 : ℕ) : ℝ)) ^ 4 - 1 / (Real.log k) ^ 4) :=
              Finset.sum_le_sum fun k hk => by rw [Real.norm_eq_abs]; exact ht_bound k (Finset.mem_Ico.mp hk).1
          _ = (C₁ / 4) * ∑ k ∈ Ico 3 n, (1 / (Real.log ((k - 1 : ℕ) : ℝ)) ^ 4 - 1 / (Real.log k) ^ 4) := by
              rw [Finset.mul_sum]
          _ ≤ (C₁ / 4) * (1 / (Real.log ((3 - 1 : ℕ) : ℝ)) ^ 4) :=
              mul_le_mul_of_nonneg_left (htel 3 n le_rfl hn3.le) (by positivity)
          _ = (C₁ / 4) * (1 / (Real.log 2) ^ 4) := by norm_num
      linarith
  have hsumm : Summable t := Summable.of_norm hsumm_norm
  let C_inf := ∑' k, t k
  refine ⟨C_inf, C₁ / Real.log 3 + 4 * C₁, by positivity, ?_⟩
  intro N hN
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hsum_eq : ∑ k ∈ Ioc 0 N, (vonMangoldt k - 1 - if k = 1 then C_inf else 0) / (k : ℝ) =
      A N / (N : ℝ) + (∑ k ∈ Finset.range N, t k) - C_inf := by
    have hsep : ∑ k ∈ Ioc 0 N, (vonMangoldt k - 1 - if k = 1 then C_inf else 0) / (k : ℝ) =
        (∑ k ∈ Ioc 0 N, (vonMangoldt k - 1) / (k : ℝ)) -
        (∑ k ∈ Ioc 0 N, (if k = 1 then C_inf else 0) / (k : ℝ)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      ring
    rw [hsep, abel_sum_div (fun k => vonMangoldt k - 1) N hN1]
    have hc1 : ∑ k ∈ Ioc 0 N, (if k = 1 then C_inf else 0) / (k : ℝ) = C_inf := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro k _ hk; simp [hk]
      · intro h1; exact absurd (Finset.mem_Ioc.mpr ⟨by omega, hN1⟩) h1
    rw [hc1]
    have hrange : ∑ k ∈ Finset.range N, t k = ∑ k ∈ Ico 1 N, A k / ((k : ℝ) * ((k : ℝ) + 1)) := by
      have hr : Finset.range N = insert 0 (Ico 1 N) := by
        ext x; simp only [mem_range, mem_insert, mem_Ico]; omega
      rw [hr, Finset.sum_insert (by simp)]
      have ht0 : t 0 = 0 := by simp [t]
      rw [ht0, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      simp only [t, if_pos hk1]
    rw [hrange]
  rw [hsum_eq]
  have htail_eq : (∑ k ∈ Finset.range N, t k) - C_inf = -(∑' m : ℕ, t (N + m)) := by
    have h := hsumm.sum_add_tsum_nat_add N
    have hcomm : (∑' i : ℕ, t (i + N)) = ∑' m : ℕ, t (N + m) := by
      congr 1; ext m; rw [add_comm]
    rw [hcomm] at h
    linarith
  have htail_norm : |∑' m : ℕ, t (N + m)| ≤ (C₁ / 4) * (1 / (Real.log ((N - 1 : ℕ) : ℝ)) ^ 4) := by
    have hs_shift : Summable (fun m : ℕ => ‖t (N + m)‖) :=
      hsumm_norm.comp_injective (add_right_injective N)
    have hle1 : |∑' m : ℕ, t (N + m)| ≤ ∑' m : ℕ, ‖t (N + m)‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_tsum_le_tsum_norm hs_shift
    have hle2 : ∑' m : ℕ, ‖t (N + m)‖ ≤ (C₁ / 4) * (1 / (Real.log ((N - 1 : ℕ) : ℝ)) ^ 4) := by
      refine hs_shift.tsum_le_of_sum_range_le ?_
      intro M
      have hre : ∑ m ∈ Finset.range M, ‖t (N + m)‖ = ∑ k ∈ Ico N (N + M), ‖t k‖ := by
        refine Finset.sum_nbij' (fun m => N + m) (fun k => k - N) ?_ ?_ ?_ ?_ ?_
        · intro m hm; simp only [mem_range, mem_Ico] at hm ⊢; omega
        · intro k hk; simp only [mem_range, mem_Ico] at hk ⊢; omega
        · intro m _; omega
        · intro k hk; simp only [mem_Ico] at hk; omega
        · intro m _; rfl
      rw [hre]
      calc ∑ k ∈ Ico N (N + M), ‖t k‖
          ≤ ∑ k ∈ Ico N (N + M), (C₁ / 4) * (1 / (Real.log ((k - 1 : ℕ) : ℝ)) ^ 4 - 1 / (Real.log k) ^ 4) :=
            Finset.sum_le_sum fun k hk => by rw [Real.norm_eq_abs]; exact ht_bound k (by have := (Finset.mem_Ico.mp hk).1; omega)
        _ = (C₁ / 4) * ∑ k ∈ Ico N (N + M), (1 / (Real.log ((k - 1 : ℕ) : ℝ)) ^ 4 - 1 / (Real.log k) ^ 4) := by
            rw [Finset.mul_sum]
        _ ≤ (C₁ / 4) * (1 / (Real.log ((N - 1 : ℕ) : ℝ)) ^ 4) :=
            mul_le_mul_of_nonneg_left (htel N (N + M) hN (Nat.le_add_right N M)) (by positivity)
    exact hle1.trans hle2
  have hlog_half : (1 / 2 : ℝ) * Real.log N ≤ Real.log ((N - 1 : ℕ) : ℝ) := by
    have hsq : (N : ℝ) ≤ (((N - 1 : ℕ) : ℝ)) ^ 2 := by
      have : N ≤ (N - 1) ^ 2 := by
        obtain ⟨m, rfl⟩ : ∃ m, N = m + 3 := ⟨N - 3, by omega⟩
        have hm : m + 3 - 1 = m + 2 := by omega
        rw [hm]
        nlinarith
      exact_mod_cast this
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have h1 := Real.log_le_log hNpos hsq
    rw [Real.log_pow] at h1
    push_cast at h1
    linarith
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlogN1_pos : 0 < Real.log ((N - 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N - 1))
  have hpow4 : (1 / 16 : ℝ) * (Real.log N) ^ 4 ≤ (Real.log ((N - 1 : ℕ) : ℝ)) ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) hlog_half 4
    linarith [show ((1 / 2 : ℝ) * Real.log N) ^ 4 = (1 / 16 : ℝ) * (Real.log N) ^ 4 by ring]
  have hinv4 : 1 / (Real.log ((N - 1 : ℕ) : ℝ)) ^ 4 ≤ 16 / (Real.log N) ^ 4 := by
    rw [div_le_div_iff₀ (pow_pos hlogN1_pos 4) (pow_pos hlogN_pos 4)]
    linarith
  have hAN : |A N / (N : ℝ)| ≤ (C₁ / Real.log 3) / (Real.log N) ^ 4 := by
    rw [abs_div, hA_eq, abs_of_pos (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < N)]
    have hle := hpsi N hN2
    have hlog3 : Real.log 3 ≤ Real.log (N : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have h1 : |Chebyshev.psi (N : ℝ) - (N : ℝ)| / (N : ℝ) ≤ C₁ / (Real.log N) ^ 5 := by
      rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < N)]
      calc |Chebyshev.psi (N : ℝ) - (N : ℝ)|
          ≤ C₁ * (N : ℝ) / (Real.log N) ^ 5 := hle
        _ = C₁ / (Real.log N) ^ 5 * (N : ℝ) := by ring
    have h2 : C₁ / (Real.log N) ^ 5 ≤ (C₁ / Real.log 3) / (Real.log N) ^ 4 := by
      rw [div_le_div_iff₀ (pow_pos hlogN_pos 5) (pow_pos hlogN_pos 4)]
      have hpow5 : (Real.log (N : ℝ)) ^ 5 = (Real.log (N : ℝ)) ^ 4 * Real.log (N : ℝ) := by ring
      rw [hpow5]
      have : C₁ * Real.log 3 ≤ C₁ * Real.log (N : ℝ) := mul_le_mul_of_nonneg_left hlog3 hC₁.le
      have hmul : C₁ * (Real.log (N : ℝ)) ^ 4 ≤ (C₁ / Real.log 3) * ((Real.log (N : ℝ)) ^ 4 * Real.log (N : ℝ)) := by
        rw [show (C₁ / Real.log 3) * ((Real.log (N : ℝ)) ^ 4 * Real.log (N : ℝ)) =
            (C₁ * Real.log (N : ℝ) / Real.log 3) * (Real.log (N : ℝ)) ^ 4 by ring]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [le_div_iff₀ hlog3_pos]
        exact this
      exact hmul
    exact h1.trans h2
  calc |A N / (N : ℝ) + ∑ k ∈ Finset.range N, t k - C_inf|
      = |A N / (N : ℝ) + ((∑ k ∈ Finset.range N, t k) - C_inf)| := by ring_nf
    _ ≤ |A N / (N : ℝ)| + |(∑ k ∈ Finset.range N, t k) - C_inf| := abs_add_le _ _
    _ = |A N / (N : ℝ)| + |∑' m : ℕ, t (N + m)| := by rw [htail_eq, abs_neg]
    _ ≤ (C₁ / Real.log 3) / (Real.log N) ^ 4 + (C₁ / 4) * (16 / (Real.log N) ^ 4) := by
        have := htail_norm.trans (mul_le_mul_of_nonneg_left hinv4 (by positivity))
        linarith
    _ = (C₁ / Real.log 3 + 4 * C₁) / (Real.log N) ^ 4 := by ring

-- Main bootstrap theorem
theorem h1_of_inputs
    (h_mo_bound : ∀ N : ℕ, |∑ d ∈ Icc 1 N, ((μ d : ℤ) : ℝ) / (d : ℝ)| ≤ 1)
    (h_mo_limit : Tendsto (fun x : ℝ => ∑ d ∈ Icc 1 ⌊x⌋₊,
      ((μ d : ℤ) : ℝ) / (d : ℝ) * Real.log (x / (d : ℝ))) atTop (𝓝 1))
    (h_pnt : ∃ c > 0, Asymptotics.IsBigO Filter.atTop (Chebyshev.psi - id)
      (fun x : ℝ => x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2)))) :
    ∀ᶠ U : ℕ in atTop,
      7 / 8 + |∑ d ∈ Ioc 0 U, (μ d : ℝ) / d| * (4 * Real.log ((U : ℝ) + 1)) ≤
        ∑ d ∈ Ioc 0 U, -(μ d : ℝ) / d * Real.log d := by
  obtain ⟨C_inf, C₂, hC₂, hF_bound⟩ := exists_c_inf_and_F_bound (psi_err_pow_five h_pnt)
  let M0 : ℕ → ℝ := fun N => ∑ d ∈ Ioc 0 N, (μ d : ℝ) / d
  let L0 : ℕ → ℝ := fun N => ∑ d ∈ Ioc 0 N, -(μ d : ℝ) / d * Real.log d
  let I0 : ℕ → ℝ := fun N => ∑ d ∈ Ioc 0 N, (μ d : ℝ) / d * Real.log ((N : ℝ) / d)
  let f : ℕ → ℝ := fun k => vonMangoldt k - 1 - if k = 1 then C_inf else 0
  let F : ℕ → ℝ := fun N => ∑ k ∈ Ioc 0 N, f k / k
  have hM0_le1 : ∀ N : ℕ, |M0 N| ≤ 1 := by
    intro N
    have hI : Ioc 0 N = Icc 1 N := by ext x; simp only [mem_Ioc, mem_Icc]; omega
    simpa only [M0, hI] using h_mo_bound N
  have hI0_tendsto : Tendsto I0 atTop (𝓝 1) := by
    have hcomp := h_mo_limit.comp tendsto_natCast_atTop_atTop
    refine hcomp.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N _
    simp only [Function.comp_apply, Nat.floor_natCast, I0]
    have hI : Ioc 0 N = Icc 1 N := by ext x; simp only [mem_Ioc, mem_Icc]; omega
    rw [hI]
  have hI0_split : ∀ U : ℕ, 1 ≤ U → I0 U = Real.log U * M0 U + L0 U := by
    intro U hU
    simp only [I0, M0, L0, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd1 : 1 ≤ d := (Finset.mem_Ioc.mp hd).1
    have hU0 : (U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [Real.log_div hU0 hd0]
    ring
  -- Exact convolution sum identity for U >= 1
  have hconv : ∀ U : ℕ, 1 ≤ U →
      ∑ n ∈ Ioc 0 U, ∑ x ∈ n.divisorsAntidiagonal, ((μ x.1 : ℝ) / x.1) * (f x.2 / x.2) =
        L0 U - 1 - C_inf * M0 U := by
    intro U hU
    have hterm : ∀ n ∈ Ioc 0 U,
        ∑ x ∈ n.divisorsAntidiagonal, ((μ x.1 : ℝ) / x.1) * (f x.2 / x.2) =
          -(μ n : ℝ) / n * Real.log n - (if n = 1 then (1 : ℝ) else 0) - C_inf * ((μ n : ℝ) / n) := by
      intro n hn
      have hn1 : 1 ≤ n := (Finset.mem_Ioc.mp hn).1
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hfactor : ∑ x ∈ n.divisorsAntidiagonal, ((μ x.1 : ℝ) / x.1) * (f x.2 / x.2) =
          (∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * f x.2) / (n : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x hx => ?_
        have hmul : (x.1 : ℝ) * (x.2 : ℝ) = (n : ℝ) := by
          exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hx).1
        rw [← hmul]; ring
      rw [hfactor]
      have hsplit : ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * f x.2 =
          (∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * vonMangoldt x.2) -
          (∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * (zeta : ArithmeticFunction ℝ) x.2) -
          C_inf * (∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * (if x.2 = 1 then (1 : ℝ) else 0)) := by
        simp_rw [f, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        · congr 1
          refine Finset.sum_congr rfl fun x hx => ?_
          have hx2 : x.2 ≠ 0 := right_ne_zero_of_mul (by rw [(Nat.mem_divisorsAntidiagonal.mp hx).1]; omega)
          simp [hx2]
        · refine Finset.sum_congr rfl fun x _ => ?_
          split_ifs <;> ring
      rw [hsplit]
      have h1 : ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * vonMangoldt x.2 = -((μ n : ℝ) * Real.log n) := by
        have := moebius_mul_vonMangoldt n
        rwa [ArithmeticFunction.mul_apply] at this
      have h2 : ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * (zeta : ArithmeticFunction ℝ) x.2 =
          if n = 1 then (1 : ℝ) else 0 := by
        have := congrArg (fun g : ArithmeticFunction ℝ => g n) (coe_moebius_mul_coe_zeta (R := ℝ))
        rw [ArithmeticFunction.mul_apply] at this
        simpa [ArithmeticFunction.one_apply] using this
      have h3 : ∑ x ∈ n.divisorsAntidiagonal, (μ x.1 : ℝ) * (if x.2 = 1 then (1 : ℝ) else 0) = (μ n : ℝ) := by
        rw [Finset.sum_eq_single (n, 1)]
        · simp
        · intro x hx hne
          have hx2 : x.2 ≠ 1 := by
            intro h1; apply hne
            have := (Nat.mem_divisorsAntidiagonal.mp hx).1
            exact Prod.ext (by rw [h1, mul_one] at this; exact this) h1
          simp [hx2]
        · intro hmem
          exact absurd (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one n, by omega⟩) hmem
      rw [h1, h2, h3]
      by_cases hn_eq : n = 1
      · subst hn_eq; simp
      · simp only [if_neg hn_eq]; ring
    rw [Finset.sum_congr rfl hterm]
    simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hone : ∑ n ∈ Ioc 0 U, (if n = 1 then (1 : ℝ) else 0) = 1 := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro k _ hk; simp [hk]
      · intro h1; exact absurd (Finset.mem_Ioc.mpr ⟨by omega, hU⟩) h1
    rw [hone]
  -- Bound on sum_{k in Ico 1 Y} |f k / k| for Y >= 4
  have hL1_f : ∃ C₃ : ℝ, 0 < C₃ ∧ ∀ Y : ℕ, 4 ≤ Y →
      ∑ k ∈ Ico 1 Y, |f k / (k : ℝ)| ≤ 2 * Real.log Y + C₃ := by
    refine ⟨|C_inf| + C_inf + C₂ / (Real.log 3) ^ 4 + 2, by
      have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have : 0 ≤ |C_inf| + C_inf := by linarith [neg_abs_le C_inf]
      positivity, ?_⟩
    intro Y hY
    have hY1 : 1 ≤ Y - 1 := by omega
    have hY3 : 3 ≤ Y - 1 := by omega
    have hI : Ico 1 Y = Ioc 0 (Y - 1) := by ext k; simp only [mem_Ico, mem_Ioc]; omega
    rw [hI]
    have hstep : ∀ k ∈ Ioc 0 (Y - 1), |f k / (k : ℝ)| ≤
        vonMangoldt k / k + 1 / k + (if k = 1 then |C_inf| else 0) / k := by
      intro k hk
      have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hk).1
      rw [abs_div, abs_of_pos hkpos]
      have h1 : |f k| ≤ vonMangoldt k + 1 + (if k = 1 then |C_inf| else 0) := by
        simp only [f]
        have hvm : 0 ≤ vonMangoldt k := ArithmeticFunction.vonMangoldt_nonneg
        calc |vonMangoldt k - 1 - (if k = 1 then C_inf else 0)|
            ≤ |vonMangoldt k - 1| + |if k = 1 then C_inf else 0| := abs_sub _ _
          _ ≤ (|vonMangoldt k| + |1|) + (if k = 1 then |C_inf| else 0) := by
              have hite : |if k = 1 then C_inf else 0| = if k = 1 then |C_inf| else 0 := by
                split_ifs <;> simp
              rw [hite]
              linarith [abs_sub (vonMangoldt k) 1]
          _ = vonMangoldt k + 1 + (if k = 1 then |C_inf| else 0) := by
              rw [abs_of_nonneg hvm, abs_one]
      have := div_le_div_of_nonneg_right h1 hkpos.le
      linarith [add_div (vonMangoldt k + 1) (if k = 1 then |C_inf| else 0) (k : ℝ),
                add_div (vonMangoldt k) 1 (k : ℝ)]
    have hsum1 := Finset.sum_le_sum hstep
    simp_rw [Finset.sum_add_distrib] at hsum1
    have hc_sum : ∑ k ∈ Ioc 0 (Y - 1), (if k = 1 then |C_inf| else 0) / (k : ℝ) = |C_inf| := by
      rw [Finset.sum_eq_single 1]
      · simp
      · intro k _ hk; simp [hk]
      · intro h1; exact absurd (Finset.mem_Ioc.mpr ⟨by omega, hY1⟩) h1
    have hvm_sum : ∑ k ∈ Ioc 0 (Y - 1), vonMangoldt k / (k : ℝ) =
        F (Y - 1) + C_inf + ∑ k ∈ Ioc 0 (Y - 1), (1 : ℝ) / k := by
      have hc2 : ∑ k ∈ Ioc 0 (Y - 1), (if k = 1 then C_inf else 0) / (k : ℝ) = C_inf := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro k _ hk; simp [hk]
        · intro h1; exact absurd (Finset.mem_Ioc.mpr ⟨by omega, hY1⟩) h1
      have hF_exp : F (Y - 1) = (∑ k ∈ Ioc 0 (Y - 1), vonMangoldt k / (k : ℝ)) -
          (∑ k ∈ Ioc 0 (Y - 1), (1 : ℝ) / (k : ℝ)) - C_inf := by
        have hstep1 : F (Y - 1) = (∑ k ∈ Ioc 0 (Y - 1), vonMangoldt k / (k : ℝ)) -
            (∑ k ∈ Ioc 0 (Y - 1), (1 : ℝ) / (k : ℝ)) -
            (∑ k ∈ Ioc 0 (Y - 1), (if k = 1 then C_inf else 0) / (k : ℝ)) := by
          simp only [F, f]
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        rw [hstep1, hc2]
      linarith
    have hF_le : F (Y - 1) ≤ C₂ / (Real.log 3) ^ 4 := by
      have h1 := (le_abs_self _).trans (hF_bound (Y - 1) hY3)
      have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
      have hlog_le : Real.log 3 ≤ Real.log ((Y - 1 : ℕ) : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hY3)
      have h2 : C₂ / (Real.log ((Y - 1 : ℕ) : ℝ)) ^ 4 ≤ C₂ / (Real.log 3) ^ 4 :=
        div_le_div_of_nonneg_left hC₂.le (pow_pos hlog3 4) (pow_le_pow_left₀ hlog3.le hlog_le 4)
      exact h1.trans h2
    have hH_le : ∑ k ∈ Ioc 0 (Y - 1), (1 : ℝ) / k ≤ Real.log Y + 1 := by
      have h1 := harmonic_le_log_add_one (Y - 1) hY1
      have h2 : Real.log ((Y - 1 : ℕ) : ℝ) ≤ Real.log Y :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < Y - 1)) (by exact_mod_cast (by omega : Y - 1 ≤ Y))
      linarith
    rw [hc_sum, hvm_sum] at hsum1
    linarith
  obtain ⟨C₃, hC₃, hL1⟩ := hL1_f
  -- Master hyperbola bound: for U >= 4, 4 <= Y <= U, and B >= sup_{N >= U/Y} |M0 N|
  have hmaster : ∀ (U Y : ℕ) (B : ℝ), 4 ≤ Y → Y ≤ U → 0 ≤ B →
      (∀ N : ℕ, U / Y ≤ N → |M0 N| ≤ B) →
      |(Real.log U + C_inf) * M0 U| ≤
        |I0 U - 1| + (Real.log U + 1) * (C₂ / (Real.log Y) ^ 4) +
        (2 * Real.log Y + C₃) * (2 * B) := by
    intro U Y B hY4 hYU hB hMB
    have hU1 : 1 ≤ U := by omega
    have hY1 : 1 ≤ Y := by omega
    have hkey : (Real.log U + C_inf) * M0 U =
        (I0 U - 1) - (∑ d ∈ Ioc 0 (U / Y), ((μ d : ℝ) / d) * F (U / d)) -
        (∑ k ∈ Ico 1 Y, (f k / k) * (M0 (U / k) - M0 (U / Y))) := by
      have h1 := hconv U hU1
      rw [hyperbola_split (fun d => (μ d : ℝ) / d) (fun k => f k / k) U Y hY1] at h1
      have h2 : ∑ k ∈ Ico 1 Y, (f k / k) * (∑ d ∈ Ioc (U / Y) (U / k), (μ d : ℝ) / d) =
          ∑ k ∈ Ico 1 Y, (f k / k) * (M0 (U / k) - M0 (U / Y)) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        congr 1
        have hkY : k ≤ Y := (Finset.mem_Ico.mp hk).2.le
        have hle : U / Y ≤ U / k := Nat.div_le_div_left hkY (Finset.mem_Ico.mp hk).1
        have hD0 : 0 ≤ U / Y := Nat.zero_le _
        have hsp : Ioc 0 (U / k) = Ioc 0 (U / Y) ∪ Ioc (U / Y) (U / k) := by
          ext d; simp only [mem_union, mem_Ioc]
          constructor
          · rintro ⟨h1, h2⟩
            rcases le_or_gt d (U / Y) with h | h
            · exact Or.inl ⟨h1, h⟩
            · exact Or.inr ⟨h, h2⟩
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨h1, h2.trans hle⟩
            · exact ⟨lt_of_le_of_lt hD0 h1, h2⟩
        have hdj : Disjoint (Ioc 0 (U / Y)) (Ioc (U / Y) (U / k)) := by
          rw [Finset.disjoint_left]; intro d a b; simp only [mem_Ioc] at a b; exact absurd a.2 (not_le.mpr b.1)
        simp only [M0]
        rw [hsp, Finset.sum_union hdj]
        ring
      rw [h2] at h1
      have h3 := hI0_split U hU1
      linarith
    rw [hkey]
    have hT1 : |∑ d ∈ Ioc 0 (U / Y), ((μ d : ℝ) / d) * F (U / d)| ≤
        (Real.log U + 1) * (C₂ / (Real.log Y) ^ 4) := by
      have h1 := Finset.abs_sum_le_sum_abs (fun d => ((μ d : ℝ) / d) * F (U / d)) (Ioc 0 (U / Y))
      have h2 : ∑ d ∈ Ioc 0 (U / Y), |((μ d : ℝ) / d) * F (U / d)| ≤
          ∑ d ∈ Ioc 0 (U / Y), ((1 : ℝ) / d) * (C₂ / (Real.log Y) ^ 4) := by
        refine Finset.sum_le_sum fun d hd => ?_
        have hd1 : 1 ≤ d := (Finset.mem_Ioc.mp hd).1
        have hdD : d ≤ U / Y := (Finset.mem_Ioc.mp hd).2
        have hYd : Y ≤ U / d := by
          rw [Nat.le_div_iff_mul_le (by omega : 0 < d)]
          rw [mul_comm]
          exact (Nat.le_div_iff_mul_le (by omega : 0 < Y)).1 hdD
        have hF_d : |F (U / d)| ≤ C₂ / (Real.log Y) ^ 4 := by
          have h1 := hF_bound (U / d) (by omega)
          have hlogY : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
          have hlog_le : Real.log (Y : ℝ) ≤ Real.log ((U / d : ℕ) : ℝ) :=
            Real.log_le_log (by positivity) (by exact_mod_cast hYd)
          exact h1.trans (div_le_div_of_nonneg_left hC₂.le (pow_pos hlogY 4) (pow_le_pow_left₀ hlogY.le hlog_le 4))
        rw [abs_mul, abs_div, abs_of_pos (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < d)]
        have hmu : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
        have hmu_div : |(μ d : ℝ)| / (d : ℝ) ≤ (1 : ℝ) / d :=
          div_le_div_of_nonneg_right hmu (by positivity)
        exact mul_le_mul hmu_div hF_d (abs_nonneg _) (by positivity)
      rw [← Finset.sum_mul] at h2
      have hH : ∑ d ∈ Ioc 0 (U / Y), (1 : ℝ) / d ≤ Real.log U + 1 := by
        have hsub : Ioc 0 (U / Y) ⊆ Ioc 0 U := Finset.Ioc_subset_Ioc_right (Nat.div_le_self U Y)
        have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun d : ℕ => (1 : ℝ) / d) hsub (fun _ _ _ => by positivity)
        exact hle.trans (harmonic_le_log_add_one U hU1)
      have hlogY : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < Y))
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hH (by positivity)))
    have hT2 : |∑ k ∈ Ico 1 Y, (f k / k) * (M0 (U / k) - M0 (U / Y))| ≤
        (2 * Real.log Y + C₃) * (2 * B) := by
      have h1 := Finset.abs_sum_le_sum_abs (fun k => (f k / k) * (M0 (U / k) - M0 (U / Y))) (Ico 1 Y)
      have h2 : ∑ k ∈ Ico 1 Y, |(f k / k) * (M0 (U / k) - M0 (U / Y))| ≤
          ∑ k ∈ Ico 1 Y, |f k / k| * (2 * B) := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [abs_mul]
        have hkY : k ≤ Y := (Finset.mem_Ico.mp hk).2.le
        have hle : U / Y ≤ U / k := Nat.div_le_div_left hkY (Finset.mem_Ico.mp hk).1
        have hdiff : |M0 (U / k) - M0 (U / Y)| ≤ 2 * B := by
          have := abs_sub (M0 (U / k)) (M0 (U / Y))
          linarith [hMB (U / k) hle, hMB (U / Y) le_rfl]
        exact mul_le_mul_of_nonneg_left hdiff (abs_nonneg _)
      rw [← Finset.sum_mul] at h2
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right (hL1 Y hY4) (by positivity)))
    calc |(I0 U - 1) - (∑ d ∈ Ioc 0 (U / Y), ((μ d : ℝ) / d) * F (U / d)) -
          (∑ k ∈ Ico 1 Y, (f k / k) * (M0 (U / k) - M0 (U / Y)))|
        ≤ |(I0 U - 1) - (∑ d ∈ Ioc 0 (U / Y), ((μ d : ℝ) / d) * F (U / d))| +
          |∑ k ∈ Ico 1 Y, (f k / k) * (M0 (U / k) - M0 (U / Y))| := abs_sub _ _
      _ ≤ (|I0 U - 1| + |∑ d ∈ Ioc 0 (U / Y), ((μ d : ℝ) / d) * F (U / d)|) +
          |∑ k ∈ Ico 1 Y, (f k / k) * (M0 (U / k) - M0 (U / Y))| := by
            linarith [abs_sub (I0 U - 1) (∑ d ∈ Ioc 0 (U / Y), ((μ d : ℝ) / d) * F (U / d))]
      _ ≤ |I0 U - 1| + (Real.log U + 1) * (C₂ / (Real.log Y) ^ 4) + (2 * Real.log Y + C₃) * (2 * B) := by
            linarith
  -- Cutoff Y(U) = floor(exp((log U)^(1/3)))
  let Y : ℕ → ℕ := fun U => ⌊Real.exp ((Real.log (U : ℝ)) ^ ((1 : ℝ) / 3))⌋₊
  have hlogU_atTop : Tendsto (fun U : ℕ => Real.log (U : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow13_atTop : Tendsto (fun U : ℕ => (Real.log (U : ℝ)) ^ ((1 : ℝ) / 3)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hlogU_atTop
  have hY_props : ∀ᶠ U : ℕ in atTop,
      4 ≤ Y U ∧ Y U ≤ U ∧
      (1 / 2 : ℝ) * (Real.log U) ^ ((1 : ℝ) / 3) ≤ Real.log (Y U) ∧
      Real.log (Y U) ≤ (Real.log U) ^ ((1 : ℝ) / 3) ∧
      (1 / 2 : ℝ) * Real.log U ≤ Real.log ((U / Y U : ℕ) : ℝ) ∧
      (1 / 2 : ℝ) * Real.log U ≤ Real.log U + C_inf ∧
      1 ≤ Real.log U := by
    have h1 : ∀ᶠ U : ℕ in atTop, (4 : ℝ) ≤ (Real.log (U : ℝ)) ^ ((1 : ℝ) / 3) :=
      hpow13_atTop.eventually (eventually_ge_atTop 4)
    have h2 : ∀ᶠ U : ℕ in atTop, 4 * (Real.log (U : ℝ)) ^ ((1 : ℝ) / 3) ≤ Real.log (U : ℝ) := by
      have hdiv : Tendsto (fun U : ℕ => (Real.log (U : ℝ)) ^ ((1 : ℝ) / 3) / Real.log (U : ℝ)) atTop (𝓝 0) := by
        have ht : Tendsto (fun x : ℝ => x ^ (-(2 / 3 : ℝ))) atTop (𝓝 0) :=
          tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2 / 3)
        refine (ht.comp hlogU_atTop).congr' ?_
        filter_upwards [hlogU_atTop.eventually (eventually_gt_atTop 0)] with U hU
        simp only [Function.comp_apply]
        have h1 : (Real.log (U : ℝ)) ^ ((1 : ℝ) / 3) / Real.log (U : ℝ) =
            (Real.log (U : ℝ)) ^ ((1 : ℝ) / 3) / (Real.log (U : ℝ)) ^ (1 : ℝ) := by
          rw [Real.rpow_one]
        rw [h1, ← Real.rpow_sub hU]
        congr 1; norm_num
      filter_upwards [hdiv.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4)),
        hlogU_atTop.eventually (eventually_gt_atTop 0)] with U hU hpos
      rw [div_le_iff₀ hpos] at hU; linarith
    have h3 : ∀ᶠ U : ℕ in atTop, 2 * |C_inf| + 4 ≤ Real.log (U : ℝ) :=
      hlogU_atTop.eventually (eventually_ge_atTop (2 * |C_inf| + 4))
    filter_upwards [h1, h2, h3, eventually_ge_atTop 16] with U h1U h2U h3U hU16
    set t := (Real.log (U : ℝ)) ^ ((1 : ℝ) / 3)
    have ht4 : 4 ≤ t := h1U
    have hexp_ge : (5 : ℝ) ≤ Real.exp t := by
      have := Real.add_one_le_exp t
      linarith
    have hY4 : 4 ≤ Y U := by
      apply Nat.le_floor
      linarith
    have hY_le_exp : (Y U : ℝ) ≤ Real.exp t := Nat.floor_le (Real.exp_pos t).le
    have hexp_lt_Y1 : Real.exp t < (Y U : ℝ) + 1 := Nat.lt_floor_add_one (Real.exp t)
    have hY_ge_half : Real.exp t / 2 ≤ (Y U : ℝ) := by
      have : (4 : ℝ) ≤ Y U := by exact_mod_cast hY4
      linarith
    have hYU_real : (Y U : ℝ) ≤ (U : ℝ) := by
      have ht_le : t ≤ Real.log (U : ℝ) := by linarith
      calc (Y U : ℝ) ≤ Real.exp t := hY_le_exp
        _ ≤ Real.exp (Real.log (U : ℝ)) := Real.exp_le_exp.mpr ht_le
        _ = (U : ℝ) := Real.exp_log (by positivity)
    have hYU : Y U ≤ U := by exact_mod_cast hYU_real
    have hlogY_upper : Real.log (Y U) ≤ t := by
      calc Real.log (Y U) ≤ Real.log (Real.exp t) := Real.log_le_log (by exact_mod_cast (by omega : 0 < Y U)) hY_le_exp
        _ = t := Real.log_exp t
    have hlogY_lower : (1 / 2 : ℝ) * t ≤ Real.log (Y U) := by
      have hlog2_lt1 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      calc (1 / 2 : ℝ) * t ≤ t - Real.log 2 := by linarith
        _ = Real.log (Real.exp t / 2) := by rw [Real.log_div (Real.exp_pos t).ne' (by norm_num), Real.log_exp]
        _ ≤ Real.log (Y U) := Real.log_le_log (by positivity) hY_ge_half
    have hD_lower : (1 / 2 : ℝ) * Real.log U ≤ Real.log ((U / Y U : ℕ) : ℝ) := by
      have hD_real : (U : ℝ) / (2 * Real.exp t) ≤ ((U / Y U : ℕ) : ℝ) := by
        have h1 : (U : ℝ) / (Y U : ℝ) - 1 < ((U / Y U : ℕ) : ℝ) := by
          have := Nat.lt_floor_add_one ((U : ℝ) / (Y U : ℝ))
          rw [Nat.floor_div_eq_div] at this
          linarith
        have hU_over_exp : (U : ℝ) / Real.exp t ≥ 2 := by
          rw [ge_iff_le, le_div_iff₀ (Real.exp_pos t)]
          have hlog2_le : Real.log 2 + t ≤ Real.log (U : ℝ) := by
            have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
            linarith
          calc 2 * Real.exp t = Real.exp (Real.log 2 + t) := by
                rw [Real.exp_add, Real.exp_log (by norm_num)]
            _ ≤ Real.exp (Real.log (U : ℝ)) := Real.exp_le_exp.mpr hlog2_le
            _ = (U : ℝ) := Real.exp_log (by positivity)
        have h2 : (U : ℝ) / Real.exp t ≤ (U : ℝ) / (Y U : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast (by omega : 0 < Y U)) hY_le_exp
        linarith [show (U : ℝ) / (2 * Real.exp t) = (U : ℝ) / Real.exp t / 2 by ring]
      have hlog2_le1 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc (1 / 2 : ℝ) * Real.log U
          ≤ Real.log U - (Real.log 2 + t) := by linarith
        _ = Real.log ((U : ℝ) / (2 * Real.exp t)) := by
            rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by norm_num) (Real.exp_pos t).ne', Real.log_exp]
        _ ≤ Real.log ((U / Y U : ℕ) : ℝ) := Real.log_le_log (by positivity) hD_real
    refine ⟨hY4, hYU, hlogY_lower, hlogY_upper, hD_lower, ?_, by linarith [abs_nonneg C_inf]⟩
    linarith [neg_abs_le C_inf]
  -- Pass 1: Using |M0 N| <= 1, prove eventually |M0 U| <= C4 * (log U)^(-2/3)
  have hI0_bdd : ∀ᶠ U : ℕ in atTop, |I0 U - 1| ≤ 1 := by
    have h := hI0_tendsto.eventually (Metric.ball_mem_nhds (1 : ℝ) (by norm_num : (0 : ℝ) < 1))
    filter_upwards [h] with U hU
    rw [Real.dist_eq] at hU
    exact hU.le
  have hpass1 : ∃ C₄ : ℝ, 0 < C₄ ∧ ∀ᶠ U : ℕ in atTop,
      |M0 U| ≤ C₄ * (Real.log (U : ℝ)) ^ (-(2 / 3 : ℝ)) := by
    let C₄ : ℝ := 2 * (1 + 32 * C₂ + 2 * (2 + C₃))
    refine ⟨C₄, by positivity, ?_⟩
    filter_upwards [hY_props, hI0_bdd] with U hYp hIb
    rcases hYp with ⟨hY4, hYU, hlogY_lo, hlogY_hi, _, hlogC, hlog1⟩
    have hM := hmaster U (Y U) 1 hY4 hYU (by norm_num) (fun N _ => hM0_le1 N)
    set L := Real.log (U : ℝ)
    set t := L ^ ((1 : ℝ) / 3)
    have hLpos : 0 < L := by linarith
    have ht1 : 1 ≤ t := Real.one_le_rpow hlog1 (by norm_num)
    have htpos : 0 < t := by linarith
    have hT1 : (L + 1) * (C₂ / (Real.log (Y U)) ^ 4) ≤ 32 * C₂ * t := by
      have hpow : (1 / 16 : ℝ) * t ^ 4 ≤ (Real.log (Y U)) ^ 4 := by
        have := pow_le_pow_left₀ (by positivity) hlogY_lo 4
        linarith [show ((1 / 2 : ℝ) * t) ^ 4 = (1 / 16 : ℝ) * t ^ 4 by ring]
      have hdiv : C₂ / (Real.log (Y U)) ^ 4 ≤ 16 * C₂ / t ^ 4 := by
        rw [div_le_div_iff₀ (pow_pos (by linarith) 4) (pow_pos htpos 4)]
        nlinarith
      have ht3 : t ^ 3 = L := by
        rw [← Real.rpow_natCast t 3, ← Real.rpow_mul hLpos.le]
        norm_num
      have ht4 : t ^ 4 = L * t := by
        calc t ^ 4 = t ^ 3 * t := by ring
          _ = L * t := by rw [ht3]
      calc (L + 1) * (C₂ / (Real.log (Y U)) ^ 4)
          ≤ (2 * L) * (16 * C₂ / (L * t)) := by
            rw [← ht4]
            exact mul_le_mul (by linarith) hdiv (by positivity) (by positivity)
        _ = 32 * C₂ / t := by field_simp; ring
        _ ≤ 32 * C₂ * t := by
            rw [div_le_iff₀ htpos]
            have : 1 ≤ t * t := by nlinarith
            nlinarith
    have hT2 : (2 * Real.log (Y U) + C₃) * (2 * 1) ≤ 2 * (2 + C₃) * t := by
      nlinarith
    have hRHS : |(L + C_inf) * M0 U| ≤ (1 + 32 * C₂ + 2 * (2 + C₃)) * t := by
      have : 1 ≤ 1 * t := by linarith
      linarith
    rw [abs_mul, abs_of_pos (by linarith : 0 < L + C_inf)] at hRHS
    have hdivL : |M0 U| ≤ C₄ * (t / L) := by
      have hhalf : (1 / 2 : ℝ) * L * |M0 U| ≤ (1 + 32 * C₂ + 2 * (2 + C₃)) * t := by
        have := mul_le_mul_of_nonneg_right hlogC (abs_nonneg (M0 U))
        linarith
      rw [show C₄ * (t / L) = (2 * (1 + 32 * C₂ + 2 * (2 + C₃))) * t / L by ring]
      rw [le_div_iff₀ hLpos]
      linarith
    have htL : t / L = L ^ (-(2 / 3 : ℝ)) := by
      have h1 : t / L = L ^ ((1 : ℝ) / 3) / L ^ (1 : ℝ) := by rw [Real.rpow_one]
      rw [h1, ← Real.rpow_sub hLpos]
      congr 1; norm_num
    rwa [htL] at hdivL
  obtain ⟨C₄, hC₄, hM0_pass1⟩ := hpass1
  -- Pass 2: Plug pass 1 bound back into hmaster to prove (log U + C_inf) * |M0 U| -> 0
  have hD_atTop : Tendsto (fun U : ℕ => U / Y U) atTop atTop := by
    have hlogD : Tendsto (fun U : ℕ => Real.log ((U / Y U : ℕ) : ℝ)) atTop atTop := by
      refine tendsto_atTop_mono' atTop ?_ (hlogU_atTop.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 2))
      filter_upwards [hY_props] with U hYp
      exact hYp.2.2.2.2.1
    rw [tendsto_atTop_atTop] at hlogD ⊢
    intro b
    obtain ⟨U₀, hU₀⟩ := hlogD (Real.log (max (b : ℝ) 1) + 1)
    refine ⟨U₀, fun U hU => ?_⟩
    have h1 := hU₀ U hU
    have h2 : Real.log (max (b : ℝ) 1) < Real.log ((U / Y U : ℕ) : ℝ) := by linarith
    have hpos : (0 : ℝ) < (U / Y U : ℕ) := by
      by_contra hle
      push Not at hle
      have hz : ((U / Y U : ℕ) : ℝ) = 0 := le_antisymm hle (Nat.cast_nonneg _)
      rw [hz, Real.log_zero] at h2
      have : 0 ≤ Real.log (max (b : ℝ) 1) := Real.log_nonneg (le_max_right _ _)
      linarith
    have h3 : max (b : ℝ) 1 < ((U / Y U : ℕ) : ℝ) := (Real.log_lt_log_iff (by positivity) hpos).mp h2
    exact_mod_cast (le_max_left (b : ℝ) 1).trans h3.le
  rw [Filter.eventually_atTop] at hM0_pass1
  obtain ⟨N₁, hN₁⟩ := hM0_pass1
  have hlogM0_tendsto : Tendsto (fun U : ℕ => Real.log (U : ℝ) * M0 U) atTop (𝓝 0) := by
    have hbound : ∀ᶠ U : ℕ in atTop,
        |(Real.log U + C_inf) * M0 U| ≤
          |I0 U - 1| + (32 * C₂ + 4 * (2 + C₃) * (2 * C₄)) * (Real.log (U : ℝ)) ^ (-(1 / 3 : ℝ)) := by
      have hDN1 : ∀ᶠ U : ℕ in atTop, max N₁ 3 ≤ U / Y U :=
        hD_atTop.eventually (eventually_ge_atTop (max N₁ 3))
      filter_upwards [hY_props, hDN1] with U hYp hD_ge
      rcases hYp with ⟨hY4, hYU, hlogY_lo, hlogY_hi, hlogD_lo, hlogC, hlog1⟩
      set L := Real.log (U : ℝ)
      set t := L ^ ((1 : ℝ) / 3)
      have hLpos : 0 < L := by linarith
      have ht1 : 1 ≤ t := Real.one_le_rpow hlog1 (by norm_num)
      have htpos : 0 < t := by linarith
      let B : ℝ := 2 * C₄ * L ^ (-(2 / 3 : ℝ))
      have hB_nn : 0 ≤ B := by positivity
      have hMB : ∀ N : ℕ, U / Y U ≤ N → |M0 N| ≤ B := by
        intro N hN
        have hN_ge : N₁ ≤ N := (le_max_left N₁ 3).trans (hD_ge.trans hN)
        have h1 := hN₁ N hN_ge
        have hlogN_ge : (1 / 2 : ℝ) * L ≤ Real.log (N : ℝ) := by
          have hDpos : (0 : ℝ) < (U / Y U : ℕ) := by exact_mod_cast (by have := (le_max_right N₁ 3).trans hD_ge; omega : 0 < U / Y U)
          exact hlogD_lo.trans (Real.log_le_log hDpos (by exact_mod_cast hN))
        have hpow_le : (Real.log (N : ℝ)) ^ (-(2 / 3 : ℝ)) ≤ ((1 / 2 : ℝ) * L) ^ (-(2 / 3 : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) hlogN_ge (by norm_num)
        have h2pow : ((1 / 2 : ℝ) * L) ^ (-(2 / 3 : ℝ)) ≤ 2 * L ^ (-(2 / 3 : ℝ)) := by
          rw [Real.mul_rpow (by norm_num) hLpos.le]
          have hhalf : (1 / 2 : ℝ) ^ (-(2 / 3 : ℝ)) ≤ 2 := by
            rw [show (1 / 2 : ℝ) = (2 : ℝ)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
                ← Real.rpow_neg (by norm_num)]
            norm_num
            calc (2 : ℝ) ^ ((2 : ℝ) / 3) ≤ (2 : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = 2 := Real.rpow_one 2
          exact mul_le_mul_of_nonneg_right hhalf (by positivity)
        have h3 := h1.trans (mul_le_mul_of_nonneg_left (hpow_le.trans h2pow) hC₄.le)
        linarith
      have hM := hmaster U (Y U) B hY4 hYU hB_nn hMB
      have hT1 : (L + 1) * (C₂ / (Real.log (Y U)) ^ 4) ≤ 32 * C₂ * L ^ (-(1 / 3 : ℝ)) := by
        have hpow : (1 / 16 : ℝ) * t ^ 4 ≤ (Real.log (Y U)) ^ 4 := by
          have := pow_le_pow_left₀ (by positivity) hlogY_lo 4
          linarith [show ((1 / 2 : ℝ) * t) ^ 4 = (1 / 16 : ℝ) * t ^ 4 by ring]
        have hdiv : C₂ / (Real.log (Y U)) ^ 4 ≤ 16 * C₂ / t ^ 4 := by
          rw [div_le_div_iff₀ (pow_pos (by linarith) 4) (pow_pos htpos 4)]
          nlinarith
        have ht3 : t ^ 3 = L := by
          rw [← Real.rpow_natCast t 3, ← Real.rpow_mul hLpos.le]
          norm_num
        have ht4 : t ^ 4 = L * t := by
          calc t ^ 4 = t ^ 3 * t := by ring
            _ = L * t := by rw [ht3]
        have htinv : t⁻¹ = L ^ (-(1 / 3 : ℝ)) := by
          rw [← Real.rpow_neg_one, ← Real.rpow_mul hLpos.le]
          congr 1; norm_num
        calc (L + 1) * (C₂ / (Real.log (Y U)) ^ 4)
            ≤ (2 * L) * (16 * C₂ / (L * t)) := by
              rw [← ht4]
              exact mul_le_mul (by linarith) hdiv (by positivity) (by positivity)
          _ = 32 * C₂ * t⁻¹ := by field_simp; norm_num
          _ = 32 * C₂ * L ^ (-(1 / 3 : ℝ)) := by rw [htinv]
      have hT2 : (2 * Real.log (Y U) + C₃) * (2 * B) ≤ 4 * (2 + C₃) * (2 * C₄) * L ^ (-(1 / 3 : ℝ)) := by
        have hmul_pow : t * L ^ (-(2 / 3 : ℝ)) = L ^ (-(1 / 3 : ℝ)) := by
          rw [← Real.rpow_add hLpos]
          congr 1; norm_num
        have h1 : 2 * Real.log (Y U) + C₃ ≤ (2 + C₃) * t := by nlinarith
        calc (2 * Real.log (Y U) + C₃) * (2 * B)
            ≤ ((2 + C₃) * t) * (2 * (2 * C₄ * L ^ (-(2 / 3 : ℝ)))) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = 2 * (2 + C₃) * (2 * C₄) * (t * L ^ (-(2 / 3 : ℝ))) := by ring
          _ = 2 * (2 + C₃) * (2 * C₄) * L ^ (-(1 / 3 : ℝ)) := by rw [hmul_pow]
          _ ≤ 4 * (2 + C₃) * (2 * C₄) * L ^ (-(1 / 3 : ℝ)) := by
              have : 0 ≤ (2 + C₃) * (2 * C₄) * L ^ (-(1 / 3 : ℝ)) := by positivity
              linarith
      linarith
    have hRHS_zero : Tendsto (fun U : ℕ =>
        |I0 U - 1| + (32 * C₂ + 4 * (2 + C₃) * (2 * C₄)) * (Real.log (U : ℝ)) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun U : ℕ => |I0 U - 1|) atTop (𝓝 0) := by
        have := (hI0_tendsto.sub_const 1).abs
        simpa using this
      have h2 : Tendsto (fun U : ℕ => (Real.log (U : ℝ)) ^ (-(1 / 3 : ℝ))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp hlogU_atTop
      simpa using h1.add (h2.const_mul (32 * C₂ + 4 * (2 + C₃) * (2 * C₄)))
    have hLC_zero : Tendsto (fun U : ℕ => (Real.log (U : ℝ) + C_inf) * M0 U) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero_norm' (a := fun U : ℕ =>
          |I0 U - 1| + (32 * C₂ + 4 * (2 + C₃) * (2 * C₄)) * (Real.log (U : ℝ)) ^ (-(1 / 3 : ℝ))) ?_ hRHS_zero
      filter_upwards [hbound] with U hU
      simpa only [Real.norm_eq_abs, abs_abs] using hU
    have hratio : Tendsto (fun U : ℕ => Real.log (U : ℝ) / (Real.log (U : ℝ) + C_inf)) atTop (𝓝 1) := by
      have hdiv : Tendsto (fun U : ℕ => C_inf / Real.log (U : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hlogU_atTop
      have h1 : Tendsto (fun U : ℕ => (1 + C_inf / Real.log (U : ℝ))⁻¹) atTop (𝓝 1) := by
        have := (hdiv.const_add 1).inv₀ (by norm_num)
        simpa using this
      refine h1.congr' ?_
      filter_upwards [hY_props] with U hYp
      have hLpos : (0 : ℝ) < Real.log (U : ℝ) := by linarith [hYp.2.2.2.2.2.2]
      have hLCpos : (0 : ℝ) < Real.log (U : ℝ) + C_inf := by linarith [hYp.2.2.2.2.2.1]
      field_simp
    have hprod := hratio.mul hLC_zero
    rw [one_mul] at hprod
    refine hprod.congr' ?_
    filter_upwards [hY_props] with U hYp
    have hLCpos : (0 : ℝ) < Real.log (U : ℝ) + C_inf := by linarith [hYp.2.2.2.2.2.1, hYp.2.2.2.2.2.2]
    field_simp
  -- Final assembly: L0 U -> 1 and |M0 U| * (4 * log (U + 1)) -> 0
  have hL0_tendsto : Tendsto L0 atTop (𝓝 1) := by
    have h1 := hI0_tendsto.sub hlogM0_tendsto
    rw [sub_zero] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with U hU
    linarith [hI0_split U hU]
  have hM0_log1_tendsto : Tendsto (fun U : ℕ => |M0 U| * (4 * Real.log ((U : ℝ) + 1))) atTop (𝓝 0) := by
    have habs : Tendsto (fun U : ℕ => |Real.log (U : ℝ) * M0 U|) atTop (𝓝 0) := by
      simpa using hlogM0_tendsto.abs
    refine squeeze_zero_norm' (a := fun U : ℕ => 8 * |Real.log (U : ℝ) * M0 U|) ?_ (by simpa using habs.const_mul 8)
    filter_upwards [eventually_ge_atTop 4] with U hU
    have hUpos : (0 : ℝ) < U := Nat.cast_pos.mpr (by omega)
    have hlogU_pos : 0 < Real.log (U : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < U))
    have hlog_add : Real.log ((U : ℝ) + 1) ≤ 2 * Real.log (U : ℝ) := by
      have hsq : (U : ℝ) + 1 ≤ (U : ℝ) ^ 2 := by
        have : (4 : ℝ) ≤ U := by exact_mod_cast hU
        nlinarith
      have h1 := Real.log_le_log (by positivity) hsq
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith
    have hlogU1_nn : 0 ≤ Real.log ((U : ℝ) + 1) := Real.log_nonneg (by linarith)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [abs_mul, abs_of_pos hlogU_pos]
    nlinarith [abs_nonneg (M0 U)]
  have hdiff : Tendsto (fun U : ℕ => L0 U - (7 / 8 + |M0 U| * (4 * Real.log ((U : ℝ) + 1))))
      atTop (𝓝 (1 - (7 / 8 + 0))) :=
    hL0_tendsto.sub (tendsto_const_nhds.add hM0_log1_tendsto)
  have hpos_lim : (0 : ℝ) < 1 - (7 / 8 + 0) := by norm_num
  filter_upwards [hdiff.eventually (Ici_mem_nhds hpos_lim)] with U hU
  linarith

end OMA.E30_H1_Bootstrap
end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/55f2b0004962688030e0ff0ba1423e88744c7f55/proofs/Erdos929.erdos_929.variants.rosser.R1.H1.R1.H1.lean (via LTS Wiki)
-- Credit: @JamesSlash (PR #12817)
noncomputable section
lemma Ŕ : type_of% @norm_pos_iff := @norm_pos_iff
lemma ŕ : type_of% @mul_le_mul := @mul_le_mul
lemma Ŗ : type_of% @mul_assoc := @mul_assoc
lemma ŗ : type_of% @lt_trans := @lt_trans
lemma Ř : type_of% @one_mul := @one_mul
lemma ř : type_of% @sub_ne_zero := @sub_ne_zero
lemma Ś : type_of% @Metric.mem_closedBall := @Metric.mem_closedBall
lemma ś : type_of% @norm_mul := @norm_mul
lemma Ŝ : type_of% @le_trans := @le_trans
lemma ŝ : type_of% @Complex.mem_reProdIm := @Complex.mem_reProdIm
lemma Ş : type_of% @one_ne_zero := @one_ne_zero
lemma ş : type_of% @mul_ne_zero := @mul_ne_zero
lemma Š : type_of% @Finset.prod_ne_zero_iff := @Finset.prod_ne_zero_iff
lemma š : type_of% @add_assoc := @add_assoc
lemma Ţ : type_of% @abs_le := @abs_le
lemma ţ : type_of% @norm_div := @norm_div
lemma Ť : type_of% @mul_comm := @mul_comm
lemma ť : type_of% @lt_of_lt_of_le := @lt_of_lt_of_le
lemma Ŧ : type_of% @sub_zero := @sub_zero
lemma ŧ : type_of% @norm_nonneg := @norm_nonneg
lemma Ũ : type_of% @Nat.cast_ne_zero := @Nat.cast_ne_zero
lemma ũ : type_of% @mul_one := @mul_one
lemma Ū : type_of% @div_pos := @div_pos
lemma ū : type_of% @sub_eq_zero := @sub_eq_zero
lemma Ŭ : type_of% @pow_ne_zero := @pow_ne_zero
lemma ŭ : type_of% @le_max_left := @le_max_left
lemma Ů : type_of% @le_max_right := @le_max_right
lemma ů : type_of% @le_of_lt := @le_of_lt
lemma Ű : type_of% @zero_lt_one := @zero_lt_one
lemma 𝓇 : type_of% @norm_ne_zero_iff := @norm_ne_zero_iff
abbrev ŏ := Real.log
abbrev œ : type_of% @AnalyticOnNhd := @AnalyticOnNhd
abbrev Œ : type_of% @deriv := @deriv
abbrev ő : type_of% @Metric.closedBall := @Metric.closedBall
abbrev Ő : type_of% @analyticOrderNatAt := @analyticOrderNatAt
abbrev Ŏ := riemannZeta
abbrev Ὧ := Finset.range
abbrev ὰ : type_of% @IntervalIntegrable := @IntervalIntegrable
abbrev ά : type_of% @DifferentiableAt := @DifferentiableAt
abbrev ὲ : type_of% @HasDerivAt := @HasDerivAt
abbrev έ : type_of% @starRingEnd := @starRingEnd
abbrev ὴ := LSeries.term
abbrev ή := Real.arctan
abbrev ὶ := Chebyshev.psi
abbrev ί := Complex.re
abbrev ὸ : type_of% @Filter.Tendsto := @Filter.Tendsto
abbrev ὺ : type_of% @AnalyticAt := @AnalyticAt
abbrev ὼ : type_of% @IsPreconnected := @IsPreconnected
abbrev ώ := Complex.im
abbrev ᾀ := ENNReal.ofReal
abbrev ᾃ : type_of% @Set.EqOn := @Set.EqOn
abbrev Ὡ := Real.exp
abbrev Ὣ := ArithmeticFunction.vonMangoldt
abbrev Ὤ := Real.sqrt
abbrev Ὦ : type_of% @Metric.ball := @Metric.ball
lemma 𝓩 : type_of% @mul_le_mul_of_nonneg_left := @mul_le_mul_of_nonneg_left
lemma 𝓪 : type_of% @riemannZeta_ne_zero_of_one_lt_re := @riemannZeta_ne_zero_of_one_lt_re
lemma 𝓫 : type_of% @ArithmeticFunction.vonMangoldt_nonneg := @ArithmeticFunction.vonMangoldt_nonneg
lemma 𝓬 : type_of% @mul_le_mul_of_nonneg_right := @mul_le_mul_of_nonneg_right
lemma 𝓭 : type_of% @Complex.norm_real := @Complex.norm_real
lemma 𝓮 : type_of% @differentiableAt_const := @differentiableAt_const
lemma 𝓯 : type_of% @Real.rpow_nonneg := @Real.rpow_nonneg
lemma 𝓰 : type_of% @Real.log_pos := @Real.log_pos
lemma 𝓱 : type_of% @Real.log_le_log := @Real.log_le_log
lemma 𝓲 : type_of% @Complex.abs_im_le_norm := @Complex.abs_im_le_norm
lemma 𝓳 : type_of% @Complex.norm_cpow_eq_rpow_re_of_pos := @Complex.norm_cpow_eq_rpow_re_of_pos
lemma 𝓴 : type_of% @abs_of_pos := @abs_of_pos
lemma 𝓵 : type_of% @div_eq_mul_inv := @div_eq_mul_inv
lemma 𝓶 : type_of% @Complex.ne_zero_of_re_pos := @Complex.ne_zero_of_re_pos
lemma 𝓷 : type_of% @Real.log_nonneg := @Real.log_nonneg
lemma 𝓸 : type_of% @Metric.ball_subset_closedBall := @Metric.ball_subset_closedBall
lemma 𝓹 : type_of% @Metric.closedBall_subset_closedBall := @Metric.closedBall_subset_closedBall
lemma 𝓺 : type_of% @mul_nonneg := @mul_nonneg
lemma 𝓻 : type_of% @Real.norm_eq_abs := @Real.norm_eq_abs
lemma 𝓼 : type_of% @ArithmeticFunction.LSeriesSummable_vonMangoldt := @ArithmeticFunction.LSeriesSummable_vonMangoldt
lemma 𝓽 : type_of% @Or.inl := @Or.inl
lemma 𝓾 : type_of% @riemannZeta_ne_zero_of_one_le_re := @riemannZeta_ne_zero_of_one_le_re
lemma 𝓿 : type_of% @div_le_div_of_nonneg_left := @div_le_div_of_nonneg_left
lemma 𝔀 : type_of% @analyticAt_const := @analyticAt_const
lemma 𝔁 : type_of% @sq_nonneg := @sq_nonneg
lemma 𝔂 : type_of% @differentiableAt_riemannZeta := @differentiableAt_riemannZeta
lemma 𝔃 : type_of% @DifferentiableAt.const_cpow := @DifferentiableAt.const_cpow
lemma 𝔄 : type_of% @intervalIntegral.norm_integral_le_of_norm_le_const := @intervalIntegral.norm_integral_le_of_norm_le_const
lemma 𝔅 : type_of% @sub_eq_add_neg := @sub_eq_add_neg
lemma 𝔇 : type_of% @div_nonneg := @div_nonneg
lemma 𝔈 : type_of% @congr_arg := @congr_arg
lemma 𝔉 : type_of% @one_div := @one_div
lemma 𝔊 : type_of% @Complex.norm_natCast_cpow_of_re_ne_zero := @Complex.norm_natCast_cpow_of_re_ne_zero
lemma 𝔍 : type_of% @continuous_const := @continuous_const
lemma 𝔎 : type_of% @self_mem_nhdsWithin := @self_mem_nhdsWithin
lemma 𝔏 : type_of% @intervalIntegral.integral_congr := @intervalIntegral.integral_congr
lemma 𝔐 : type_of% @nhdsWithin_le_nhds := @nhdsWithin_le_nhds
lemma 𝔑 : type_of% @Set.Finite.mem_toFinset := @Set.Finite.mem_toFinset
lemma 𝔒 : type_of% @norm_add_le_of_le := @norm_add_le_of_le
lemma 𝔓 : type_of% @measurableSet_Ioi := @measurableSet_Ioi
lemma 𝔔 : type_of% @Real.sqrt_eq_rpow := @Real.sqrt_eq_rpow
lemma 𝔖 : type_of% @Real.rpow_le_rpow_of_exponent_le := @Real.rpow_le_rpow_of_exponent_le
lemma 𝔗 : type_of% @ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div := @ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div
lemma 𝔘 : type_of% @hasDerivAt_id := @hasDerivAt_id
lemma 𝔙 : type_of% @Complex.continuous_re := @Complex.continuous_re
lemma 𝔚 : type_of% @Filter.eventually_gt_atTop := @Filter.eventually_gt_atTop
lemma 𝔛 : type_of% @intervalIntegral.integral_add := @intervalIntegral.integral_add
lemma 𝔜 : type_of% @Real.exp_nonneg := @Real.exp_nonneg
lemma 𝔞 : type_of% @Nat.cast_nonneg := @Nat.cast_nonneg
lemma 𝔟 : type_of% @Pi.sub_apply := @Pi.sub_apply
lemma 𝔠 : type_of% @Real.norm_of_nonneg := @Real.norm_of_nonneg
lemma 𝔡 : type_of% @zero_le_one := @zero_le_one
lemma 𝔢 : type_of% @norm_neg := @norm_neg
lemma 𝔣 : type_of% @Real.rpow_two := @Real.rpow_two
lemma 𝔤 : type_of% @Real.rpow_add := @Real.rpow_add
lemma 𝔥 : type_of% @Finset.sum_congr := @Finset.sum_congr
lemma 𝔦 : type_of% @mem_closedBall_iff_norm := @mem_closedBall_iff_norm
lemma 𝔧 : type_of% @neg_div := @neg_div
lemma 𝔨 : type_of% @div_mul_cancel₀ := @div_mul_cancel₀
lemma 𝔩 : type_of% @convex_halfSpace_re_gt := @convex_halfSpace_re_gt
lemma 𝔪 : type_of% @abs_mul := @abs_mul
lemma 𝔬 : type_of% @norm_add_le := @norm_add_le
lemma 𝔭 : type_of% @inv_anti₀ := @inv_anti₀
lemma 𝔮 : type_of% @div_le_iff₀ := @div_le_iff₀
lemma 𝔯 : type_of% @Or.inr := @Or.inr
lemma 𝔰 : type_of% @Continuous.const_cpow := @Continuous.const_cpow
lemma 𝔱 : type_of% @Finset.mul_sum := @Finset.mul_sum
lemma 𝔲 : type_of% @tendsto_nhds_unique := @tendsto_nhds_unique
lemma 𝔳 : type_of% @differentiableAt_id := @differentiableAt_id
lemma 𝔴 : type_of% @analyticOnNhd_const := @analyticOnNhd_const
lemma 𝔵 : type_of% @abs_of_nonneg := @abs_of_nonneg
lemma 𝔶 : type_of% @Real.rpow_neg := @Real.rpow_neg
lemma 𝔷 : type_of% @tendsto_const_nhds := @tendsto_const_nhds
lemma 𝔸 : type_of% @one_add_one_eq_two := @one_add_one_eq_two
lemma 𝔹 : type_of% @intervalIntegral.integral_const_mul := @intervalIntegral.integral_const_mul
lemma 𝔻 : type_of% @continuousAt_const := @continuousAt_const
lemma 𝔼 : type_of% @Complex.re_le_norm := @Complex.re_le_norm
lemma Q₀ : type_of% @isOpen_lt := @isOpen_lt
lemma 𝔾 : type_of% @Finset.sum_nonneg := @Finset.sum_nonneg
lemma 𝕀 : type_of% @pow_le_pow_left₀ := @pow_le_pow_left₀
lemma 𝕁 : type_of% @le_rfl := @le_rfl
lemma 𝕂 : type_of% @intervalIntegral.integral_of_le := @intervalIntegral.integral_of_le
lemma 𝕃 : type_of% @Set.mapsTo_image := @Set.mapsTo_image
lemma 𝕄 : type_of% @DifferentiableAt.fun_finsetProd := @DifferentiableAt.fun_finsetProd
lemma 𝕆 : type_of% @riemannZeta_eulerProduct_tprod := @riemannZeta_eulerProduct_tprod
lemma 𝕊 : type_of% @Complex.cpow_eq_zero_iff := @Complex.cpow_eq_zero_iff
lemma 𝕋 : type_of% @eq_or_ne := @eq_or_ne
lemma 𝕌 : type_of% @Set.mem_ofPred_eq := @Set.mem_ofPred_eq
lemma 𝕍 : type_of% @subset_rfl := @subset_rfl
lemma 𝕎 : type_of% @abs_nonneg := @abs_nonneg
lemma 𝕏 : type_of% @Finset.sum_range_add_sum_Ico := @Finset.sum_range_add_sum_Ico

section
lemma DifferentiableAt.comp_ofReal {e : ℂ → ℂ} {z : ℝ} (ű : ά ℂ e z) :
    ά ℝ (λ x : ℝ ↦ e x) z :=
  ű.hasDerivAt.comp_ofReal.differentiableAt
end
section
open Complex Set Topology
open scoped Interval
variable {z w : ℂ} {c : ℝ}
def À (z w : ℂ) : Set ℂ :=
  [[z.re, w.re]] ×ℂ {z.im} ∪ {z.re} ×ℂ [[z.im, w.im]] ∪
    [[z.re, w.re]] ×ℂ {w.im} ∪ {w.re} ×ℂ [[z.im, w.im]]
lemma left_not_mem_uIoo {a b : ℝ} : a ∉ uIoo a b :=
  λ ⟨h1, h2⟩ ↦ (left_lt_sup.mp h2) (le_of_not_ge (inf_lt_left.mp h1))
lemma right_not_mem_uIoo {a b : ℝ} : b ∉ uIoo a b :=
  λ ⟨h1, h2⟩ ↦ (right_lt_sup.mp h2) (le_of_not_ge (inf_lt_right.mp h1))
lemma ne_left_of_mem_uIoo {a b c : ℝ} (ű : c ∈ uIoo a b) : c ≠ a :=
  λ h ↦ left_not_mem_uIoo (h ▸ ű)
lemma ne_right_of_mem_uIoo {a b c : ℝ} (ű : c ∈ uIoo a b) : c ≠ b :=
  λ h ↦ right_not_mem_uIoo (h ▸ ű)
lemma Á (z w : ℂ) : À z w ⊆ Rectangle z w := by
  intro x ű
  obtain ⟨⟨h | h⟩ | h⟩ | h := ű
  · exact ⟨h.1, h.2 ▸ left_mem_uIcc⟩
  · exact ⟨h.1 ▸ left_mem_uIcc, h.2⟩
  · exact ⟨h.1, h.2 ▸ right_mem_uIcc⟩
  · exact ⟨h.1 ▸ right_mem_uIcc, h.2⟩
lemma Â {z w p : ℂ}
    (h : p.re ≠ z.re ∧ p.re ≠ w.re ∧ p.im ≠ z.im ∧ p.im ≠ w.im) :
    Disjoint (À z w) {p} := by
  refine disjoint_singleton_right.mpr ?_
  simp_rw [À, mem_union, not_or]
  exact ⟨⟨⟨λ ű ↦ h.2.2.1 ű.2, λ ű ↦ h.1 ű.1⟩, λ ű ↦ h.2.2.2 ű.2⟩,
    λ ű ↦ h.2.1 ű.1⟩
lemma Ã {z w p : ℂ} :
    Rectangle z w ∈ 𝓝 p ↔ p ∈ (uIoo z.re w.re) ×ℂ (uIoo z.im w.im) := by
  simp_rw [← mem_interior_iff_mem_nhds, Rectangle, interior_reProdIm, uIoo, uIcc,
    interior_Icc]
lemma Ä (z w : ℂ) :
    MapsTo (λ (y : ℝ) ↦ ↑z.re + ↑y * I) [[z.im, w.im]] (À z w) :=
  (𝕃 _ _).mono 𝕍 λ _ ↦
    by simp_all [verticalSegment_eq, À]
lemma Å (z w : ℂ) :
    MapsTo (λ (y : ℝ) ↦ ↑w.re + ↑y * I) [[z.im, w.im]] (À z w) :=
  (𝕃 _ _).mono 𝕍 λ _ ↦
    by simp_all [verticalSegment_eq, À]
lemma Æ (z w : ℂ) :
    MapsTo (λ (x : ℝ) ↦ ↑x + z.im * I) [[z.re, w.re]] (À z w) :=
  (𝕃 _ _).mono 𝕍 λ _ ↦
    by simp_all [horizontalSegment_eq, À]
lemma Ç (z w : ℂ) :
    MapsTo (λ (x : ℝ) ↦ ↑x + w.im * I) [[z.re, w.re]] (À z w) :=
  (𝕃 _ _).mono 𝕍 λ _ ↦
    by simp_all [horizontalSegment_eq, À]
lemma È {z w p : ℂ}
    (Ų : Rectangle z w ∈ 𝓝 p) :
    p ∉ À z w := by
  refine disjoint_right.mp (Â ?_) rfl
  have ű := Ã.mp Ų
  exact ⟨ne_left_of_mem_uIoo ű.1, ne_right_of_mem_uIoo ű.1,
    ne_left_of_mem_uIoo ű.2, ne_right_of_mem_uIoo ű.2⟩
end
section
open Complex BigOperators Nat Classical Real Topology Filter
open Set MeasureTheory intervalIntegral Asymptotics
open scoped Interval
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : ℂ → E} {z w p c A : ℂ}
  {x Ŷ ŵ y Ŵ ų σ : ℝ}
def É (f : ℂ → E) (x₁ x₂ y : ℝ) : E :=
    ∫ x in x₁..x₂, f (x + y * I)
def Ê (f : ℂ → E) (x y₁ y₂ : ℝ) : E :=
    I • ∫ y in y₁..y₂, f (x + y * I)
def Ë (f : ℂ → E) (z w : ℂ) : E :=
    É f z.re w.re z.im - É f z.re w.re w.im +
    Ê f w.re z.im w.im - Ê f z.re z.im w.im
abbrev Ì (f : ℂ → E) (z w : ℂ) : E :=
    (1 / (2 * π * I)) • Ë f z w
abbrev Í (f : ℂ → E) (s : Set ℂ) : Prop :=
    DifferentiableOn ℂ f s
lemma Î [CompleteSpace E]
    {s : Set ℂ} {c : ℂ} (ų : s ∈ nhds c)
    (Ų : Í f (s \ {c}))
    (Ŵ : BddAbove (norm ∘ f '' (s \ {c}))) :
    ∃ (g : ℂ → E),
      Í g s ∧ ᾃ f g (s \ {c}) :=
  ⟨Function.update f c (limUnder (𝓝[{c}ᶜ] c) f),
    differentiableOn_update_limUnder_of_bddAbove ų Ų Ŵ,
    λ z ű ↦ if h : z = c then (ű.2 h).elim
      else by simp [h]⟩
lemma Í.vanishesOnRectangle [CompleteSpace E]
    {U : Set ℂ} (f_holo : Í f U)
    (hU : Rectangle z w ⊆ U) :
    Ë f z w = 0 :=
  integral_boundary_rect_eq_zero_of_differentiableOn f z w
    (f_holo.mono hU)
lemma Ï (h : ᾃ f g (À z w)) :
    Ë f z w = Ë g z w := by
  congrm ?_ - ?_ + I • ?_ - I • ?_
  all_goals refine 𝔏 λ _ _ ↦ h ?_
  · exact 𝓽 <| 𝓽 <| 𝓽 ⟨by simpa, by simp⟩
  · exact 𝓽 <| 𝔯 ⟨by simpa, by simp⟩
  · exact 𝔯 ⟨by simp, by simpa⟩
  · exact 𝓽 <| 𝓽 <| 𝔯 ⟨by simp, by simpa⟩
lemma Ð (h : ᾃ f g (À z w)) :
    Ì f z w = Ì g z w := by
  rw [Ì, Ï h]
def Ñ (f : ℂ → E) (z w : ℂ) : Prop :=
    ὰ (λ x ↦ f (x + z.im * I)) volume z.re w.re ∧
    ὰ (λ x ↦ f (x + w.im * I)) volume z.re w.re ∧
    ὰ (λ y ↦ f (w.re + y * I)) volume z.im w.im ∧
    ὰ (λ y ↦ f (z.re + y * I)) volume z.im w.im
lemma Ñ.add {f g : ℂ → E}
    (hf : Ñ f z w) (hg : Ñ g z w) :
    Ë (f + g) z w = Ë f z w + Ë g z w := by
  dsimp [Ë, É, Ê]
  have h₁ := 𝔛 hf.1 hg.1
  have h₂ := 𝔛 hf.2.1 hg.2.1
  have h₃ := 𝔛 hf.2.2.1 hg.2.2.1
  have h₄ := 𝔛 hf.2.2.2 hg.2.2.2
  rw [h₁, h₂, h₃, h₄]
  all_goals (simp; abel)
omit [NormedSpace ℂ E] in
lemma ContinuousOn.rectangleBorder_integrable (ű : ContinuousOn f (À z w)) :
    Ñ f z w :=
  ⟨(ű.comp (by fun_prop) (Æ z w)).intervalIntegrable,
    (ű.comp (by fun_prop) (Ç z w)).intervalIntegrable,
    (ű.comp (by fun_prop) (Å z w)).intervalIntegrable,
    (ű.comp (by fun_prop) (Ä z w)).intervalIntegrable⟩
omit [NormedSpace ℂ E] in
lemma ContinuousOn.rectangleBorderIntegrable (ű : ContinuousOn f (Rectangle z w)) :
    Ñ f z w :=
  ContinuousOn.rectangleBorder_integrable (ű.mono (Á z w))
omit [NormedSpace ℂ E] in
lemma ContinuousOn.rectangleBorderNoPIntegrable
    (Ų : ContinuousOn f (Rectangle z w \ {p})) (ű : p ∉ À z w) :
    Ñ f z w := by
  refine ContinuousOn.rectangleBorder_integrable (Ų.mono (subset_sdiff.mpr ?_))
  exact ⟨Á z w, disjoint_singleton_right.mpr ű⟩
lemma Í.rectangleBorderIntegrable'
    (Ų : Í f (Rectangle z w \ {p})) (ű : Rectangle z w ∈ nhds p) :
    Ñ f z w :=
  Ų.continuousOn.rectangleBorderNoPIntegrable (È ű)
lemma Í.rectangleBorderIntegrable (ű : Í f (Rectangle z w)) :
    Ñ f z w := ű.continuousOn.rectangleBorderIntegrable
lemma Ë.translate (f : ℂ → E) (z w p : ℂ) :
    Ë (λ s ↦ f (s - p)) z w = Ë f (z - p) (w - p) := by
  simp_rw [Ë, É, Ê, sub_re, sub_im,
    ← intervalIntegral.integral_comp_sub_right]
  congr <;> ext <;> congr 1 <;> simp [Complex.ext_iff]
lemma Ë.translate' (f : ℂ → E) (z w p : ℂ) :
    Ì (λ s ↦ f (s - p)) z w = Ì f (z - p) (w - p) := by
  simp_rw [Ì, Ë.translate]
lemma inv_re_add_im : (x + y * I)⁻¹ = (x - I * y) / (x ^ 2 + y ^ 2) := by
  rw [inv_def, 𝓵]
  congr <;> simp [conj_ofReal, normSq] <;> ring
lemma Ò (ű : y ≠ 0) : x ^ 2 + y ^ 2 ≠ 0 := by
  grind [𝔁 x, sq_pos_iff.mpr ű]
lemma Ó (ű : y ≠ 0) :
    Continuous λ x ↦ x / (x ^ 2 + y ^ 2) :=
  continuous_id.div (continuous_id.pow 2 |>.add 𝔍) (λ _ ↦ Ò ű)
lemma Ô (Ų : y ≠ 0) :
    ∫ x in x₁..x₂, x / (x ^ 2 + y ^ 2) =
    ŏ (x₂ ^ 2 + y ^ 2) / 2 - ŏ (x₁ ^ 2 + y ^ 2) / 2 := by
  let f (x : ℝ) : ℝ := ŏ (x ^ 2 + y ^ 2) / 2
  have ŵ {x} := HasDerivAt.add_const (y ^ 2) (by simpa using hasDerivAt_pow 2 x)
  have ű {x} : ὲ f (x / (x ^ 2 + y ^ 2)) x := by
    convert! (ŵ.log (Ò Ų)).div_const 2 using 1
    field_simp
  have Ŵ : Œ f = λ x ↦ x / (x ^ 2 + y ^ 2) := funext (λ _ ↦ ű.deriv)
  have ų : Continuous (Œ f) := by simpa only [Ŵ] using Ó Ų
  simp_rw [← ű.deriv]
  exact integral_deriv_eq_sub (λ _ _ ↦ ű.differentiableAt) (ų.intervalIntegrable _ _)
lemma Õ (ű : y ≠ 0) :
    ∫ x in x₁..x₂, y / (x ^ 2 + y ^ 2) = ή (x₂ / y) - ή (x₁ / y) := by
  nth_rewrite 1 [← 𝔨 x₁ ű, ← 𝔨 x₂ ű]
  simp_rw [← mul_integral_comp_mul_right, ← 𝔹,
    ← integral_one_div_one_add_sq]
  exact 𝔏 λ x _ ↦ by
    field_simp
    ring
lemma Ö (ű : y ≠ 0) :
    ∫ x : ℝ in x₁..x₂, A / (x + y * I) =
    A * (ŏ (x₂ ^ 2 + y ^ 2) / 2 - ŏ (x₁ ^ 2 + y ^ 2) / 2) -
    A * I * (ή (x₂ / y) - ή (x₁ / y)) := by
  have Ŵ {x : ℝ} : A / (x + y * I) = A * x / (x ^ 2 + y ^ 2) - A * I * y / (x ^ 2 + y ^ 2) := by
    ring
    simp_rw [inv_re_add_im]
    ring
  have ų : ὰ (λ x ↦ A * x / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    simp_rw [mul_div_assoc]
    norm_cast
    exact 𝔍.mul (continuous_ofReal.comp (Ó ű))
  have Ų : ὰ (λ x ↦ A * I * y / (x ^ 2 + y ^ 2)) volume x₁ x₂ := by
    apply Continuous.intervalIntegrable
    refine 𝔍.div (by fun_prop) (λ x ↦ ?_)
    norm_cast
    exact Ò ű
  simp_rw [𝔏 (λ _ _ ↦ Ŵ), integral_sub ų Ų, mul_div_assoc]
  norm_cast
  simp_rw [𝔹, integral_ofReal,
    Ô ű, Õ ű]
lemma Ø (ű : x ≠ 0) :
    ∫ y : ℝ in y₁..y₂, A / (x + y * I) =
    A / I * (ŏ (y₂ ^ 2 + (-x) ^ 2) / 2 - ŏ (y₁ ^ 2 + (-x) ^ 2) / 2) -
    A / I * I * (ή (y₂ / -x) - ή (y₁ / -x)) := by
  have ų {y : ℝ} : A / (x + y * I) = A / I / (y + ↑(-x) * I) := by
    have ŵ : x + y * I ≠ 0 := by
      contrapose! ű
      simpa using 𝔈 re ű
    have Ŵ : y + I * ↑(-x) ≠ 0 := by
      contrapose! ű
      simpa using 𝔈 im ű
    field_simp [*]
    push_cast
    ring
    simp
  have Ų : -x ≠ 0 := by rwa [neg_ne_zero]
  simp_rw [ų, Ö Ų]
lemma Ù {z w c : ℂ}
    (Ų : z.re < 0) (h2 : z.im < 0) (h3 : 0 < w.re) (ű : 0 < w.im) :
    Ë (λ s ↦ c / s) z w = 2 * I * π * c := by
  simp [Ë, É, Ê]
  rw [Ø Ų.ne, Ø h3.ne.symm]
  rw [Ö h2.ne, Ö ű.ne.symm]
  have l1 : z.im * w.re⁻¹ = (w.re * z.im⁻¹)⁻¹ := by group
  have l3 := arctan_inv_of_neg <| mul_neg_of_pos_of_neg h3 <| inv_lt_zero.mpr h2
  have l4 : w.im * z.re⁻¹ = (z.re * w.im⁻¹)⁻¹ := by group
  have l6 := arctan_inv_of_neg <| mul_neg_of_neg_of_pos Ų <| inv_pos.mpr ű
  have r1 : z.im * z.re⁻¹ = (z.re * z.im⁻¹)⁻¹ := by group
  have r3 := arctan_inv_of_pos <| mul_pos_of_neg_of_neg Ų <| inv_lt_zero.mpr h2
  have r4 : w.im * w.re⁻¹ = (w.re * w.im⁻¹)⁻¹ := by group
  have r6 := arctan_inv_of_pos <| mul_pos h3 <| inv_pos.mpr ű
  ring
  simp only [𝔉, inv_I, mul_neg, neg_mul, I_sq, neg_neg, arctan_neg, ofReal_neg,
    sub_neg_eq_add]
  rw [l1, l3, l4, l6, r1, r3, r4, r6]
  ring
  simp
  ring
lemma Ú
    (Ų : z.re ≤ w.re) (ų : z.im ≤ w.im)
    (ű : Rectangle z w ∈ 𝓝 p) :
    Ì (λ s ↦ c / (s - p)) z w = c := by
  simp [Ã, uIoo_of_le Ų, uIoo_of_le ų, ŝ] at ű
  rw [Ë.translate', Ì]
  have : 1 / (2 * ↑π * I) * (2 * I * ↑π * c) = c := by
    field_simp
  rwa [Ù]
  all_goals simp [*]
lemma Û {f g : ℂ → ℂ} {z w p A : ℂ}
    (ų : z.re ≤ w.re) (Ŵ : z.im ≤ w.im)
    (ű : Rectangle z w ∈ 𝓝 p) (ŵ : Í g (Rectangle z w))
    (Ų : ᾃ (f - λ s ↦ A / (s - p)) g (Rectangle z w \ {p})) :
    Ì f z w = A := by
  have principalPart' : ᾃ f (g + (λ s ↦ A / (s - p))) (Rectangle z w \ {p}) :=
    λ s Ŷ ↦ by rw [Pi.add_apply, ← Ų Ŷ, 𝔟, sub_add_cancel]
  have : ᾃ f (g + (λ s ↦ A / (s - p))) (À z w) :=
    principalPart'.mono <| subset_sdiff.mpr
      ⟨Á z w,
        disjoint_singleton_right.mpr
          (È ű)⟩
  rw [Ð this]
  have Ź :=
    ŵ.rectangleBorderIntegrable
  have Ÿ : Í (λ s ↦ A / (s - p)) (Rectangle z w \ {p}) := by
    apply DifferentiableOn.mono (t := {p}ᶜ)
    · apply DifferentiableOn.div
      · exact differentiableOn_const _
      · exact DifferentiableOn.sub differentiableOn_id (differentiableOn_const _)
      · exact λ x ź ↦ by
          rw [ř]
          exact ź
    · rintro s ⟨_, Ŷ⟩
      exact Ŷ
  have ŷ :=
    Í.rectangleBorderIntegrable' Ÿ ű
  rw [Ì, Ñ.add Ź ŷ, smul_add]
  rw [ŵ.vanishesOnRectangle (by rfl), smul_zero, zero_add]
  exact Ú ų Ŵ ű
lemma Ü {f : ℂ → ℂ} {p : ℂ}
    (ű : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    ∃ U ∈ 𝓝 p, BddAbove (norm ∘ f '' (U \ {p})) := by
  simp [isBigO_iff, one_mem, CStarRing.norm_of_mem_unitary] at ű
  obtain ⟨c, Ŷ⟩ := ű
  dsimp [Filter.Eventually, nhdsWithin] at Ŷ
  rw [mem_inf_principal'] at Ŷ
  obtain ⟨U, Ź, ⟨Ų, ŵ⟩⟩ := mem_nhds_iff.mp Ŷ
  use U
  constructor
  · exact IsOpen.mem_nhds Ų ŵ
  · refine bddAbove_def.mpr ?_
    use c
    intro y Ÿ
    simp at Ÿ
    obtain ⟨x, ⟨Ŵ, ų⟩, ŷ⟩ := Ÿ
    rw [← ŷ]
    simpa [ų] using Ź Ŵ
lemma Ý {z w p : ℂ} {f : ℂ → ℂ}
    (ŵ : ContinuousOn f (Rectangle z w \ {p}))
    (ų : f =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    BddAbove (norm ∘ f '' (Rectangle z w \ {p})) := by
  obtain ⟨V, ű, ŷ⟩ := Ü ų
  rw [mem_nhds_iff] at ű
  obtain ⟨W, Ŵ, Ŷ, Ų⟩ := ű
  set U := Rectangle z w
  have : U \ {p} = (U \ W) ∪ ((U ∩ W) \ {p}) := by
    ext x
    simp
    constructor
    · intro ⟨xu, x_not_p⟩
      tauto
    · intro h
      rcases h with ⟨Ź, Ÿ⟩ | ⟨⟨Ź, Ÿ⟩, h3⟩
      · refine ⟨Ź, ?_⟩
        intro h
        rw [← h] at Ų
        exact Ÿ Ų
      · tauto
  rw [this, image_union]
  apply BddAbove.union
  · apply IsCompact.bddAbove_image
    · apply IsCompact.diff _ Ŷ
      exact IsCompact.reProdIm isCompact_uIcc isCompact_uIcc
    · apply ŵ.norm.mono
      apply sdiff_subset_sdiff_right
      simpa
  · exact ŷ.mono
      (image_mono <| sdiff_subset_sdiff_left <| subset_trans inter_subset_right Ŵ)
lemma Þ {f : ℂ → ℂ} {z w p A : ℂ}
    (Ų : z.re ≤ w.re) (ų : z.im ≤ w.im)
    (ű : Rectangle z w ∈ 𝓝 p) (ŷ : Í f (Rectangle z w \ {p}))
    (ŵ : (f - (λ s ↦ A / (s - p))) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    Ì f z w = A := by
  set g := f - (λ s ↦ A / (s - p))
  have Ŵ : Í g (Rectangle z w \ {p}) := by
    apply DifferentiableOn.sub ŷ
    intro s Ź
    have : s - p ≠ 0 := ř.mpr Ź.2
    exact  DifferentiableWithinAt.div (by fun_prop) (by fun_prop) this
  have := Ý Ŵ.continuousOn ŵ
  obtain ⟨h, ⟨Ŷ, Ÿ⟩⟩ := Î ű Ŵ this
  exact Û Ų ų ű Ŷ Ÿ
end
section
section
open Finset Interval MeasureTheory
variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}
def ß (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2
lemma à : AEStronglyMeasurable ß := by
  unfold ß
  fun_prop
lemma á {x : ℝ} (ű : 0 ≤ x) : |ß x| ≤ 1 / 2 := by
  unfold ß
  refine Ţ.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le ű]
  · grind [Nat.lt_succ_floor x]
lemma â (c : 𝕜) (ų : a ≤ b) (Ų : ὰ (Œ f) volume a b)
    (ű : ∀ t ∈ Set.Icc a b, ά ℝ f t) :
    ∫ t in a..b, (t + c) * Œ f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le ų] at ű
  have : ∀ t ∈ [[a, b]], ὲ (λ (t : ℝ) ↦ t + c) 1 t := by
    intro t Ŵ
    simp
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace ű := λ t Ŵ ↦ (ű t Ŵ).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this ű (by simp) Ų]
  simp
lemma ã (ha : 0 ≤ a) (Ų : a ≤ b) (ű : ContinuousOn (Œ f) [[a, b]]) :
    ὰ (λ t ↦ Œ f t * ß t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ ű
  rw [intervalIntegrable_iff']
  apply Measure.integrableOn_of_bounded (by simp) (by have := à; fun_prop) (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x ų
  rw [Set.uIcc_of_le Ų, Set.mem_Icc] at ų
  norm_cast
  exact á (by grind)
lemma ä (ha : 0 ≤ a) (ų : a ≤ b)
    (Ų : ∀ t ∈ Set.Icc a b, ά ℝ f t) (ű : ContinuousOn (Œ f) [[a, b]]) :
    ∫ t in a..b, Œ f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, Œ f t * ß t := by
  calc
  _ = ∫ t in a..b, (Œ f t * (t + 1 / 2) -Œ f t * ß t) := by
    congr
    ext
    simp [ß]
    push_cast
    ring
  _ = (∫ t in a..b, Œ f t * (t + 1 / 2)) - ∫ t in a..b, Œ f t * ß t := intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (ã ha ų ű)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [Ť]
    rw [â _ ų ű.intervalIntegrable Ų]
lemma å (ha : 0 ≤ a) (ų : a ≤ b)
    (ű : ∀ t ∈ Set.Icc a b, ά ℝ f t)
    (Ų : ContinuousOn (Œ f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * ß a - f b * ß b + (∫ t in a..b, f t) + ∫ t in a..b, Œ f t * ß t  := by
  have := sum_mul_eq_sub_sub_integral_mul (λ _ ↦ 1) ha ų ű (Set.uIcc_of_le ų ▸ Ų).integrableOn_Icc
  simp at this
  rw [this, ← 𝕂 ų]
  rw [ä ha ų ű Ų]
  unfold ß
  push_cast
  ring
end
end
section
open Complex Topology Filter Interval Set Asymptotics
lemma æ (a x s : ℂ) : a / x ^ s = a * x ^ (-s) := by
  rw [𝓵, cpow_neg]
lemma ç {s : ℂ} (s_ne_one : s ≠ 1) :
  ὺ ℂ Ŏ s := by
  apply analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [eventually_ne_nhds s_ne_one] with z hz using 𝔂 hz
lemma è {s : ℂ} (ű : s ≠ 1) :
    ά ℂ (Œ Ŏ) s := by
  exact (ç ű).deriv.differentiableAt
lemma é {f g : ℂ → ℂ} {p : ℂ} {U : Set ℂ}
    (Ų : Í g U) (ű : U ∈ 𝓝 p) {A : ℂ}
    (ų : (f - (λ s ↦ A * (s - p)⁻¹)) =O[𝓝[≠] p] (1 : ℂ → ℂ)) :
    (f * g - (λ s ↦ A * g p * (s - p)⁻¹)) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
  have ŵ : (f * g - λ s ↦ A * g p * (s - p)⁻¹) =
      (f - λ s ↦ A * (s - p)⁻¹) * g + λ s ↦ A * slope g p s := by
    ext s; simp [slope_def_field]; ring
  rw [ŵ]
  have ŷ : g =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
    ((Ų.continuousOn.continuousWithinAt (mem_of_mem_nhds ű)).continuousAt
      ű).norm.isBoundedUnder_le.isBigO_one ℂ |>.mono inf_le_left
  have Ŷ : slope g p =O[𝓝[≠] p] (1 : ℂ → ℂ) :=
    ((hasDerivAt_iff_tendsto_slope.mp (Ų.differentiableAt ű).hasDerivAt).norm.isBoundedUnder_le).isBigO_one ℂ
  have Ŵ : ((f - λ s ↦ A * (s - p)⁻¹) * g) =O[𝓝[≠] p] (1 : ℂ → ℂ) := by
    rw [← ũ (1 : ℂ → ℂ)]; exact ų.mul ŷ
  exact Ŵ.add (Ŷ.const_mul_left A)
def ê (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Ὧ (N + 1), 1 / (n : ℂ) ^ s) +
  (- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)
lemma ë (N : ℕ) (s : ℂ) : (ê) N s =
    (∑ n ∈ Ὧ (N + 1), 1 / (n : ℂ) ^ s) +
    ((- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) := by
  simp_rw [ê, æ]; ring
lemma differentiableAt_cpow_const_of_ne (s : ℂ) {x : ℝ} (ű : 0 < x) :
    ά ℝ (λ (x : ℝ) ↦ (x : ℂ) ^ s) x := by
  apply DifferentiableAt.comp_ofReal (e := λ z ↦ z ^ s)
  apply DifferentiableAt.cpow (by simp) (by simp) (by simp [ű])
lemma one_div_cpow_eq {s : ℂ} {x : ℝ} (ű : x ≠ 0) :
    1 / (x : ℂ) ^ s = (x : ℂ) ^ (-s) := by
  refine (eq_one_div_of_mul_eq_one_left ?_).symm
  rw [← cpow_add _ _ <| mod_cast ű, neg_add_cancel, cpow_zero]
lemma ì {φ : ℝ → ℂ} {a b : ℝ} (Ŵ : 0 ≤ a) (ű : a < b)
    (ų : ∀ x ∈ [[a, b]], ὲ φ (Œ φ x) x)
    (Ų : ContinuousOn (Œ φ) [[a, b]]) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, φ n =
      (∫ x in a..b, φ x) + (⌊b⌋₊ + 1 / 2 - b) * φ b - (⌊a⌋₊ + 1 / 2 - a) * φ a
        - ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * Œ φ x := by
  rw [uIcc_of_le ű.le] at ų
  convert å Ŵ ű.le (λ t Ŷ ↦ (ų t Ŷ).differentiableAt) Ų using 1
  unfold ß
  push_cast
  suffices ∫ (x : ℝ) in a..b, (↑⌊x⌋ + 1 / 2 - ↑x) * Œ φ x = -∫ (t : ℝ) in a..b, Œ φ t * (↑t - ↑⌊t⌋₊ - 1 / 2) by
    rw [this]
    ring!
  rw [← intervalIntegral.integral_neg]
  refine 𝔏 λ x ŵ ↦ ?_
  rw [uIcc_of_le ű.le, mem_Icc] at ŵ
  rw [← Int.natCast_floor_eq_floor (by grind)]
  norm_cast
  push_cast
  ring
lemma í {a b : ℕ} (ha : a ∈ Ioo 0 b) {x : ℝ} (ű : x ∈ [[(a : ℝ), b]]) :
    0 < x := by
  rw [uIcc_of_le (by exact_mod_cast ha.2.le), mem_Icc] at ű
  grind [(by exact_mod_cast ha.1 : (0 : ℝ) < a)]
lemma î {a b : ℕ} {s : ℂ} (ű : s ≠ 1) (ha : a ∈ Ioo 0 b) :
    (∫ (x : ℝ) in a..b, 1 / (x : ℂ) ^ s) =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) := by
  convert integral_cpow (a := a) (b := b) (r := -s) ?_ using 1
  · refine 𝔏 λ x Ų ↦ one_div_cpow_eq ?_
    exact (í ha Ų).ne'
  · norm_cast; ring
  · right; refine ⟨(by grind), ?_⟩
    exact λ Ų ↦ (lt_self_iff_false 0).mp <| í ha Ų
lemma ï {s : ℂ} {x : ℝ} (ű : 0 < x) :
    ὲ (λ (t : ℝ) ↦ 1 / (t : ℂ) ^ s) (Œ (λ (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x) x := by
  exact hasDerivAt_deriv_iff.mpr <|
    DifferentiableAt.div (differentiableAt_const _)
      (differentiableAt_cpow_const_of_ne s ű) (by simp [cpow_eq_zero_iff, ű.ne'])
lemma ð {s : ℂ} (Ų : s ≠ 0) {x : ℝ} (Ŷ : 0 < x) :
    Œ (λ (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x = (λ (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))) x := by
  let r := -s - 1
  have ű : r + 1 ≠ 0 := λ ŷ ↦ by simp [neg_ne_zero.mpr Ų, r] at ŷ
  have Ŵ : r ≠ -1 := λ ŷ ↦ (ŷ ▸ ű) <| by grind
  have ų := hasDerivAt_ofReal_cpow_const' Ŷ.ne' Ŵ
  have := ų.deriv ▸ deriv_const_mul (-s) (ų).differentiableAt
  convert! this using 2
  · ext y
    by_cases ŵ : (y : ℂ) = 0
    · simp [ŵ, Ų, zero_cpow, ű]
    · have : (y : ℂ) ^ s ≠ 0 := λ Ÿ ↦ ŵ ((𝕊 _ _).mp Ÿ).1
      simp [cpow_neg, r]
      field_simp
  · simp [r]
    ring
lemma ñ {s : ℂ} (ű : s ≠ 0) {a b : ℕ} (ha : a ∈ Ioo 0 b) :
    ContinuousOn (Œ (λ (t : ℝ) ↦ 1 / (t : ℂ) ^ s)) [[a, b]] := by
  have : EqOn _ (λ (t : ℝ) ↦ -s * (t : ℂ) ^ (-(s + 1))) [[a, b]] :=
    λ x Ų ↦ ð ű <| í ha Ų
  refine continuous_ofReal.continuousOn.cpow_const ?_ |>.const_smul (c := -s) |>.congr this
  exact λ x Ų ↦ ofReal_mem_slitPlane.mpr <| í ha Ų
lemma ò {a b : ℕ} {s : ℂ} (Ŵ : s ≠ 1) (ű : s ≠ 0) (ha : a ∈ Ioo 0 b) :
    ∑ n ∈ Finset.Ioc a b, 1 / (n : ℂ) ^ s =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) + 1 / 2 * (1 / b ^ (s)) - 1 / 2 * (1 / a ^ s)
      + s * ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  let φ := λ (x : ℝ) ↦ 1 / (x : ℂ) ^ s
  let φ' := λ (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))
  have ŵ : ∀ x ∈ [[(a : ℝ), b]], 0 < x := λ x ŷ ↦ í ha ŷ
  have Ŷ : ∀ x ∈ [[(a : ℝ), b]], ὲ φ (Œ φ x) x :=
    λ x ŷ ↦ ï (ŵ x ŷ)
  have ų : ∀ x ∈ [[(a : ℝ), b]], Œ φ x = φ' x := fun x ŷ ↦ ð ű (ŵ x ŷ)
  have Ų := ñ ű ha
  convert ì (by grind) (by exact_mod_cast ha.2) Ŷ Ų using 1
  · congr <;> simp [Nat.floor_natCast]
  · rw [Nat.floor_natCast, Nat.floor_natCast, ← 𝔹]
    simp_rw [mul_div, ← mul_div, φ, î Ŵ ha]
    conv => rhs; rw [𝔅]
    congr; any_goals norm_cast; simp only [𝔉, add_sub_cancel_left]
    rw [← intervalIntegral.integral_neg, 𝔏]
    simp only [φ, 𝔉] at ų
    intro x ŷ; simp_rw [ų x ŷ, φ']; ring
lemma ó (x : ℝ) : ‖(⌊x⌋ + 1/2 - x)‖ ≤ 1/2 :=
  Ţ.mpr ⟨(by grind [Int.lt_floor_add_one x]), (by grind [Int.floor_le x])⟩
open MeasureTheory in
lemma Finset.Ioc_eq_Ico (M N : ℕ) : Finset.Ioc N M = Finset.Ico (N + 1) (M + 1) := by
  ext a; simp only [Finset.mem_Ioc, Finset.mem_Ico]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega
lemma ô {N : ℕ} {f : ℕ → ℂ} (Ų : Summable f) :
    ὸ (λ (k : ℕ) ↦ ∑ n ∈ Finset.Ico N k, f n) atTop (𝓝 (∑' (n : ℕ), f (n + N))) := by
  have := Summable.hasSum_iff_tendsto_nat Ų (m := ∑' (n : ℕ), f n) |>.mp Ų.hasSum
  have ű := 𝔷 (α := ℕ) (x := ∑ i ∈ Ὧ N, f i) (f := atTop)
  have := Tendsto.sub this ű
  rw [← Ų.sum_add_tsum_nat_add N, add_comm, add_sub_cancel_right] at this
  apply this.congr'
  filter_upwards [mem_atTop (N + 1)]
  intro M ų
  rw [Finset.sum_Ico_eq_sub]
  grind
lemma cpow_tendsto {s : ℂ} (Ų : 1 < s.re) :
    Tendsto (λ (x : ℕ) ↦ (x : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
  have ű : (1 - s).re ≠ 0 := by simp; grind
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [𝔊 _ (ű)]
  rw [(by simp : (1 - s).re = - (s - 1).re)]
  apply (tendsto_rpow_neg_atTop _).comp tendsto_natCast_atTop_atTop; simp [Ų]
lemma cpow_inv_tendsto {s : ℂ} (ű : 0 < s.re) :
    Tendsto (λ (x : ℕ) ↦ ((x : ℂ) ^ s)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv, 𝔊 _ <| ne_of_gt ű]
  apply Tendsto.inv_tendsto_atTop
  exact (tendsto_rpow_atTop ű).comp tendsto_natCast_atTop_atTop
lemma õ : ∃ C, ∀ (x : ℝ), ‖⌊x⌋ + 1 / 2 - x‖ ≤ C := by
  use 1 / 2; exact ó
lemma ö {N : ℕ} {s : ℂ} (ű : 1 < s.re) :
    ὸ (λ k ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) atTop
    (𝓝 (∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s)) := by
  let f := λ (n : ℕ) ↦ 1 / (n : ℂ) ^ s
  have Ų := summable_one_div_nat_cpow.mpr ű
  simp_rw [Finset.Ioc_eq_Ico]
  convert ô (f := λ n ↦ f (n + 1)) (N := N) ?_ using 1
  · ext k
    rw [Finset.sum_Ico_add']
  · congr; ext n; simp [f]
  · rwa [summable_nat_add_iff (k := 1)]
lemma ø {N : ℕ} (Ų : 0 < N) {s : ℂ} (ű : 0 < s.re) :
    MeasureTheory.IntegrableOn (λ (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) (Ioi N)
    MeasureTheory.volume := by
  obtain ⟨c, ų⟩ := õ
  apply MeasureTheory.Integrable.bdd_mul (c := c) ?_ ?_
  · apply MeasureTheory.ae_of_all
    convert ų; simp only [← 𝓭]; simp
  · apply integrableOn_Ioi_cpow_iff (by positivity) |>.mpr (by simp [ű])
  · refine Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (by exact λ _ _ ↦ trivial) Int.measurable_floor
lemma ù {N : ℕ} (Ŵ : 0 < N) {s : ℂ} (ű : 1 < s.re) :
    ∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s =
    (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  have Ų : s ≠ 0 := λ ŵ ↦ by grind [zero_re ▸ ŵ ▸ ű]
  have ų : s ≠ 1 := λ ŵ ↦ (lt_self_iff_false _).mp <| one_re ▸ ŵ ▸ ű
  apply 𝔲 (X := ℂ) (Y := ℕ) (l := atTop)
    (f := λ k ↦ ((k : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) +
      1 / 2 * (1 / ↑k ^ s) - 1 / 2 * (1 / ↑N ^ s)
      + s * ∫ (x : ℝ) in (N : ℝ)..k, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
    (b := (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
  · apply Tendsto.congr'
      (f₁ := λ (k : ℕ) ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) (l₁ := atTop)
    · apply eventually_atTop.mpr
      use N + 1
      intro k Ŷ
      exact ò (a := N) (b := k) ų Ų ⟨Ŵ, Ŷ⟩
    · exact ö ű
  · apply (Tendsto.sub ?_ ?_).add (Tendsto.const_mul _ ?_)
    · rw [(by ring : -↑N ^ (1 - s) / (1 - s) = (0 - ↑N ^ (1 - s)) / (1 - s) + 0)]
      apply cpow_tendsto ű |>.sub_const _ |>.div_const _ |>.add
      simp_rw [mul_comm_div, Ř, 𝔉, (by congr; ring : 𝓝 (0 : ℂ) = 𝓝 ((0 : ℂ) / 2))]
      apply Tendsto.div_const <| cpow_inv_tendsto (by grind)
    · simp_rw [mul_comm_div, Ř, 𝔉, cpow_neg]; exact 𝔷
    · exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := N)
        (b := (λ (n : ℕ) ↦ (n : ℝ)))
        (ø Ŵ <| by grind) tendsto_natCast_atTop_atTop
open MeasureTheory in
lemma ú : IsOpen {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  refine IsOpen.inter isOpen_ne ?_
  exact Q₀ (g := λ (z : ℂ) ↦ z.re) (by continuity) (by continuity)
open MeasureTheory in
lemma û {r : ℝ} (Ŵ : r < 0) {N : ℕ} (ű : 0 < N) :
    IntegrableOn (λ (x : ℝ) ↦ ‖x ^ (r - 1)‖ * ‖ŏ x‖) <| Ioi N := by
  apply IntegrableOn.mono_set (hst := Ioi_subset_Ici <| le_refl (N : ℝ))
  apply LocallyIntegrableOn.integrableOn_of_isBigO_atTop (g := λ x ↦ x ^ (r / 2 - 1))
  · apply ContinuousOn.abs ?_ |>.mul ?_ |>.locallyIntegrableOn (by simp)
    · apply ContinuousOn.rpow (by fun_prop) (by fun_prop)
      intro x ŵ; left; contrapose! ű with h; exact_mod_cast h ▸ mem_Ici.mp ŵ
    · apply continuous_id.continuousOn.log ?_ |>.abs
      intro x ŵ; simp; contrapose! ű with h; exact_mod_cast h ▸ mem_Ici.mp ŵ
  · have := isLittleO_log_rpow_atTop (r := -r / 2) (by grind) |>.isBigO
    rw [isBigO_iff_eventually, eventually_atTop] at this
    obtain ⟨C, ź⟩ := this
    have Ź := ź C (by simp)
    rw [isBigO_atTop_iff_eventually_exists]
    have := eventually_atTop.mp Ź
    obtain ⟨x₀, ŷ ⟩ := this
    filter_upwards [Ź, mem_atTop x₀, mem_atTop 1]
    intro x ŵ Ÿ Ŷ
    use C
    intro y Ż
    simp
    simp at ŵ
    have Ų : 0 < y := by grind
    have : y ^ (r / 2 - 1) = y ^ (r - 1) * y ^ (-r / 2) := by
      rw [← 𝔤 Ų]; ring
    rw [this, 𝔪]
    have ų : y ≥ x₀ := by grind
    have := ŷ y ų
    simp at this
    rw [← Ŗ, Ť C, Ŗ]
    exact 𝓩 (hbc := this) (a := |y ^ (r - 1)|) (ha := by simp)
  · have := integrableOn_Ioi_rpow_iff (s := r / 2 - 1) (t := N) (by simp [ű]) |>.mpr
      (by linarith [Ŵ])
    exact integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp this |>.1
open MeasureTheory in
lemma ü {N : ℕ} (ų : 0 < N) {s : ℂ} (Ų : 0 < s.re) :
    IntegrableOn (λ (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) * (-ŏ x)) (Ioi N)
    volume := by
  simp_rw [Ŗ]
  obtain ⟨c, Ŵ⟩ := õ
  apply Integrable.bdd_mul (c := c) ?_ ?_ ?_
  · simp only [neg_add_rev, mul_neg, add_comm, ← 𝔅]
    apply integrable_norm_iff ?_ |>.mp ?_ |>.neg
    · apply ContinuousOn.mul ?_ ?_ |>.aestronglyMeasurable (by simp)
      · intro x hx
        apply ContinuousWithinAt.cpow ?_ 𝔍.continuousWithinAt ?_
        · exact RCLike.continuous_ofReal.continuousWithinAt
        · simp; grind [mem_Ioi.mp hx]
      · apply RCLike.continuous_ofReal.continuousOn.comp ?_ (mapsTo_image _ _)
        refine continuous_id.continuousOn.log ?_
        intro x hx; simp; grind [mem_Ioi.mp hx]
    · simp
      have := û (r := -s.re) (by grind) ų
      apply IntegrableOn.congr_fun this ?_ (by simp)
      intro x hx
      simp
      left
      have ű : 0 < x := by grind [mem_Ioi.mp hx]
      simp [𝓳 ű, Real.abs_rpow_of_nonneg ű.le,
        abs_eq_self.mpr ű.le]
  · apply Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (λ _ _ ↦ trivial) Int.measurable_floor
  · apply ae_of_all
    convert Ŵ with _ x; simp only [← 𝓭]; simp
open MeasureTheory in
lemma ý {N : ℕ} (ŵ : 0 < N) {s : ℂ} (ž : s ∈ {s | 0 < s.re}) :
  ὲ (λ z ↦ ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-z - 1))
    (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- ŏ x)) s := by
  simp at ž
  set f : ℝ → ℂ := λ x ↦ (⌊x⌋ : ℂ) + 1 / 2 - x
  set F : ℂ → ℝ → ℂ := λ s x ↦ (x : ℂ) ^ (- s - 1) * f x
  set F' : ℂ → ℝ → ℂ := λ s x ↦ (x : ℂ) ^ (- s - 1) * (- ŏ x) * f x
  set ε := s.re / 2
  have Ż : 0 < ε := by aesop
  set bound : ℝ → ℝ := λ x ↦ |x ^ (- s.re / 2 - 1)| * |ŏ x|
  let μ : Measure ℝ := volume.restrict (Ioi (N : ℝ))
  have Ÿ : ∀ᶠ (z : ℂ) in 𝓝 s, AEStronglyMeasurable (F z) μ := by
    have : {z : ℂ | 0 < z.re} ∈ 𝓝 s := by
      rw [mem_nhds_iff]
      refine ⟨{z | 0 < z.re}, λ ⦃a⦄ a ↦ a, Q₀ 𝔍 𝔙, ž⟩
    filter_upwards [this] with z ż
    convert! ø ŵ ż |>.aestronglyMeasurable using 1
    simp [F, f]; ext x; ring
  have ź : Integrable (F s) μ := by
    convert! ø ŵ ž |>.integrable using 1
    simp [F, f]; ext x; ring
  have Ŷ : AEStronglyMeasurable (F' s) μ := by
    convert! ü ŵ ž |>.aestronglyMeasurable using 1
    simp only [F', f]; ext x; ring
  have ų : (Ioi (N : ℝ)) ⊆ {x | 1 < x} :=
      λ x ſ ↦ lt_of_le_of_lt (by simp only [Nat.one_le_cast]; omega) <| mem_Ioi.mp ſ
  have ű : MeasurableSet {x : ℝ | 1 < x} := (isOpen_lt' 1).measurableSet
  have Ŵ :
    ∀ᵐ (x : ℝ) ∂volume.restrict {x | 1 < x}, ∀ z ∈ Ὦ s ε, ‖F' z x‖ ≤ bound x := by
    filter_upwards [self_mem_ae_restrict ű] with x ſ
    intro z ż
    simp only [F', f, bound]
    calc _ = ‖(x : ℂ) ^ (-z - 1)‖ * ‖-(ŏ x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := by
            simp only [mul_neg, 𝔉, neg_mul, 𝔢, ś, norm_real, 𝓻,
              ← (by simp : (((⌊x⌋ + 2⁻¹ - x) : ℝ) : ℂ) = (⌊x⌋ : ℂ) + 2⁻¹ - ↑x),
              norm_real]
         _ = ‖x ^ (-z.re - 1)‖ * ‖-(ŏ x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := ?_
         _ = |x ^ (-z.re - 1)| * |(ŏ x)| * |(⌊x⌋ + 1 / 2 - x)| := by simp
         _ ≤ _ := ?_
    · congr! 2
      simp [𝓳 (by linarith)]
      apply abs_eq_self.mpr ?_ |>.symm
      positivity
    · rw [Ť, ← Ŗ]
      apply 𝓬 ?_ <| 𝕎 _
      simp [ε, dist_eq] at ż
      apply Ŝ (b := 1 * |x ^ (-z.re - 1)|)
      · apply 𝓬 (Ŝ (ó _) (by grind)) <| 𝕎 _
      · simp_rw [Ř, Real.abs_rpow_of_nonneg (by grind : 0 ≤ x)]
        apply 𝔖 <| le_abs.mpr (by left; exact ſ.le)
        have := Ţ.mp <| Ŝ (abs_re_le_norm (z-s)) ż.le
        simp [neg_le_sub_iff_le_add] at this
        grind [this.1]
  have ŷ : ∀ᵐ x ∂μ, ∀ z ∈ Ὦ s ε, ‖F' z x‖ ≤ bound x := by
    apply ae_restrict_of_ae_restrict_of_subset ų
    exact Ŵ
  have Ų : Integrable bound μ := by
    simp [bound]
    convert! û (r := -s.re / 2) (by grind) ŵ using 0
  have Ź : ∀ᵐ x ∂μ, ∀ z ∈ Ὦ s ε, ὲ (λ w ↦ F w x) (F' z x) z := by
    simp only [F, F', f]
    apply ae_restrict_of_ae_restrict_of_subset ų
    filter_upwards [Ŵ, self_mem_ae_restrict ű] with x _ Ž
    intro z ż
    convert! HasDerivAt.mul_const (c := λ (w : ℂ) ↦ (x : ℂ) ^ (-w-1))
      (c' := (x : ℂ) ^ (-z-1) * -ŏ x) (d := (⌊x⌋ : ℝ) + 1 / 2 - x) ?_ using 1
    convert! HasDerivAt.comp (h := λ w ↦ -w-1) (h' := -1) (h₂ := λ w ↦ x ^ w)
      (h₂' := x ^ (-z-1) * ŏ x) (x := z) ?_ ?_ using 0
    · simp; congr! 2
    · convert! HasDerivAt.const_cpow (c := (x : ℂ)) (f := λ w ↦ w) (f' := 1) (x := -z-1)
        (hasDerivAt_id _) ?_ using 1
      · simp [mul_eq_mul_left_iff, cpow_eq_zero_iff]
        left
        rw [ofReal_log]
        grind
      · right
        intro h
        simp [ε, dist_eq, neg_eq_iff_eq_neg.mp <| ū.mp h] at ż
        have := (Ţ.mp <| Ŝ (abs_re_le_norm (-1-s)) ż.le).1
        simp [neg_le_sub_iff_le_add, le_neg_add_iff_add_le] at this
        grind
    · apply 𝔘 _ |>.neg |>.sub_const
  convert! (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := s)
    (s := Ὦ s ε) (bound := bound) (μ := μ) (Metric.ball_mem_nhds s Ż)
    Ÿ ź Ŷ ŷ Ų Ź).2 using 3
  · ext a; simp [F, f]; ring
  · simp [F', f]; ring
def þ (N : ℕ) (s : ℂ) : ℂ :=
    ∑ n ∈ Ὧ (N + 1), -1 / (n : ℂ) ^ s * ŏ n +
    (-N ^ (1 - s) / (1 - s) ^ 2 + ŏ N * N ^ (1 - s) / (1 - s)) +
    ŏ N * N ^ (-s) / 2 +
    (1 * (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1)) +
    s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- ŏ x))
lemma ÿ {N : ℕ} (ű : 0 < N) (s : ℂ) :
    ὲ (λ x ↦ -(N : ℂ) ^ (-x) / 2) (-((- ŏ N) * (N : ℂ) ^ (-s)) / 2) s := by
  convert! hasDerivAt_neg' s |>.const_cpow (c := N) (by aesop) |>.neg |>.div_const _ using 1
  simp [Ť]
lemma Ā (N : ℕ) {z : ℂ} (ű : z ≠ 0) :
    ὲ (λ z ↦ -(N : ℂ) ^ z / z)
      (((N : ℂ) ^ z / z ^ 2) - (ŏ N * N ^ z / z)) z := by
  simp_rw [𝓵]
  convert! HasDerivAt.mul (c := λ z ↦ - (N : ℂ) ^ z) (d := λ z ↦ z⁻¹)
    (c' := - (N : ℂ) ^ z * ŏ N)
    (d' := - (z ^ 2)⁻¹) ?_ ?_ using 1
  · simp
    ring
  · simp
    apply HasDerivAt.neg
    convert! HasDerivAt.const_cpow (c := (N : ℂ)) (f := id) (f' := 1) (x := z) (𝔘 z)
      (by simp [ű]) using 1
    simp
  · exact hasDerivAt_inv ű
lemma ā {N : ℕ} (ų : 0 < N) {s : ℂ} (Ų : 0 < s.re) (ű : s ≠ 1) :
    ὲ ((ê) N) (þ N s) s := by
  apply HasDerivAt.fun_sum ?_ |>.add ?_ |>.add ?_ |>.add ?_
  · intro n _
    convert! hasDerivAt_neg' s |>.const_cpow (c := n) (by aesop) using 1
    all_goals (ring; simp [cpow_neg])
  · convert! HasDerivAt.comp (h₂ := λ z ↦ -(N : ℂ) ^ z / z) (h := λ z ↦ 1 - z) (h' := -1)
      (h₂' := ((N : ℂ) ^ (1 - s) / (1 - s) ^ 2 - ŏ (N : ℝ) * (N : ℂ) ^ (1 - s) / (1 - s)))
      (x := s) ?_ ?_ using 1
    · ring
    · exact Ā N (by rw [ř]; exact ű.symm)
    · convert! hasDerivAt_const s _ |>.sub (𝔘 _) using 1; simp
  · convert! ÿ ų s using 1; simp
  · simp_rw [æ, neg_add, ← 𝔅]
    convert! 𝔘 s |>.mul <| ý ų Ų using 1
lemma Ă {N : ℕ} (ű : 0 < N) :
    Í ((ê) N) {s : ℂ | s ≠ 1 ∧ 0 < s.re} :=
  λ _ ⟨hs₁, hs₂⟩ ↦ (ā ű hs₂ hs₁).differentiableAt.differentiableWithinAt
lemma ă :
    Í (Ŏ) {s : ℂ | s ≠ 1} := by
  intro z ű
  simp at ű
  exact (𝔂 ű).differentiableWithinAt
lemma Ą {N : ℕ} (Ŵ : 0 < N) {s : ℂ} (Ų : 0 < s.re) (ű : s ≠ 1) :
    (ê) N s = Ŏ s := by
  let U := {z : ℂ | z ≠ 1 ∧ 0 < z.re}
  have ź : œ ℂ Ŏ U :=
    (ă.analyticOnNhd isOpen_ne).mono λ _ h ↦ h.1
  have Ź : œ ℂ (ê N) U := (Ă Ŵ).analyticOnNhd ú
  have Α (p : ℂ → Prop) (h : Convex ℝ {z | p z}) : ὼ {z | p z} := h.isPreconnected
  have ſ : ὼ ({z : ℂ | 1 < z.re} ∪ {z : ℂ | 0 < z.re ∧ 0 < z.im}) :=
    (𝔩 1).isPreconnected.union (2 + I) (by simp) (by simp)
      ((𝔩 0).inter (convex_halfSpace_im_gt 0)).isPreconnected
  have ž : ὼ (({z : ℂ | 1 < z.re} ∪ {z : ℂ | 0 < z.re ∧ 0 < z.im}) ∪ {z : ℂ | 0 < z.re ∧ z.im < 0}) :=
    ſ.union (2 - I) (𝓽 (by simp)) (by simp)
      ((𝔩 0).inter (convex_halfSpace_im_lt 0)).isPreconnected
  have Ž : ὼ ((({z : ℂ | 1 < z.re} ∪ {z : ℂ | 0 < z.re ∧ 0 < z.im}) ∪ {z : ℂ | 0 < z.re ∧ z.im < 0}) ∪ {z : ℂ | 0 < z.re ∧ z.re < 1}) :=
    ž.union (1 / 2 + I) (𝓽 (𝔯 (by simp))) (by norm_num)
      ((𝔩 0).inter (convex_halfSpace_re_lt 1)).isPreconnected
  have Ÿ : U = ((({z : ℂ | 1 < z.re} ∪ {z : ℂ | 0 < z.re ∧ 0 < z.im}) ∪ {z : ℂ | 0 < z.re ∧ z.im < 0}) ∪ {z : ℂ | 0 < z.re ∧ z.re < 1}) := by
    ext z; simp [U, mem_union, Complex.ext_iff]
    constructor
    · rintro ⟨hne, hre⟩
      rcases lt_trichotomy z.re 1 with h | h | h
      · exact 𝔯 ⟨hre, h⟩
      · rcases lt_or_gt_of_ne (hne h) with ŷ | ŷ
        · exact 𝓽 (𝔯 ⟨hre, ŷ⟩)
        · exact 𝓽 (𝓽 (𝔯 ⟨hre, ŷ⟩))
      · exact 𝓽 (𝓽 (𝓽 h))
    · rintro (((h | ⟨hre, ŷ⟩) | ⟨hre, ŷ⟩) | ⟨hre, hlt⟩)
      · exact ⟨λ h' ↦ by grind, by grind⟩
      · exact ⟨λ _ ↦ by grind, hre⟩
      · exact ⟨λ _ ↦ by grind, hre⟩
      · exact ⟨λ h' ↦ by grind, hre⟩
  have ų : ὼ U := Ÿ ▸ Ž
  have ż : (2 : ℂ) ∈ U := by simp [U]
  have Ŷ : s ∈ U := ⟨ű, Ų⟩
  refine (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq ź Ź ų ż ?_ Ŷ).symm
  have ŵ : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) :=
    (Q₀ 𝔍 𝔙).mem_nhds (by simp)
  filter_upwards [ŵ] with z Ż
  simp only [zeta_eq_tsum_one_div_nat_cpow Ż, ë]
  nth_rewrite 2 [𝔧]
  rw [← 𝔅, ← ù Ŵ Ż,
    ← (summable_one_div_nat_cpow.mpr Ż).sum_add_tsum_nat_add (N + 1)]
  norm_cast
lemma ą :
    (-(deriv Ŏ) / (Ŏ) - λ z ↦ (z - 1)⁻¹) =O[nhdsWithin 1 {1}ᶜ] (1 : ℂ → ℂ) := by
  let g : ℂ → ℂ := λ s ↦ 1 / 2 + s * ∫ x in Ioi ((1 : ℕ) : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-s - 1)
  have Ų : œ ℂ g {s : ℂ | 0 < s.re} := by
    refine DifferentiableOn.analyticOnNhd (λ s Ŵ ↦ ?_) (Q₀ 𝔍 𝔙)
    exact ((hasDerivAt_const s (1 / 2 : ℂ)).fun_add
      ((𝔘 s).fun_mul (ý one_pos Ŵ))).differentiableAt.differentiableWithinAt
  have ų : ∀ s : ℂ, 0 < s.re → s ≠ 1 → Ŏ s = (s - 1)⁻¹ + g s := λ s Ŵ ű ↦ by
    have ž : s ≠ 0 := λ h ↦ by rw [h] at Ŵ; simp at Ŵ
    rw [← Ą one_pos Ŵ ű, ë, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [Nat.cast_zero, Nat.cast_one, zero_cpow ž, div_zero, one_cpow, div_one, zero_add,
      neg_add, ← 𝔅, g]
    have Α := ř.mpr ű.symm
    have hs1 := ř.mpr ű
    field_simp [Α, hs1]; ring
  have Β : {s : ℂ | 0 < s.re} ∈ 𝓝 (1 : ℂ) :=
    (Q₀ 𝔍 𝔙).mem_nhds (by simp)
  have ŵ : Ŏ =ᶠ[𝓝[≠] (1 : ℂ)] λ s ↦ (s - 1)⁻¹ + g s := by
    filter_upwards [𝔐 Β, 𝔎] with s Ŵ ű using ų s Ŵ ű
  have Ŷ : deriv Ŏ =ᶠ[𝓝[≠] (1 : ℂ)] λ s ↦ -1 / (s - 1) ^ 2 + deriv g s := by
    filter_upwards [𝔐 Β, 𝔎] with s Ŵ ű
    have Ź : ({z : ℂ | 0 < z.re} ∩ {(1 : ℂ)}ᶜ) ∈ 𝓝 s :=
      ((Q₀ 𝔍 𝔙).inter isOpen_compl_singleton).mem_nhds ⟨Ŵ, ű⟩
    have ź : Ŏ =ᶠ[𝓝 s] λ z ↦ (z - 1)⁻¹ + g z := by
      filter_upwards [Ź] with z ⟨Ε, Ÿ⟩ using ų z Ε Ÿ
    have ſ : ὲ (λ z ↦ (z - 1)⁻¹) (-1 / (s - 1) ^ 2) s :=
      ((𝔘 s).sub_const 1).inv (ř.mpr ű)
    rw [ź.deriv_eq, (ſ.fun_add (Ų s Ŵ).differentiableAt.hasDerivAt).deriv]
  have ŷ : ContinuousAt (λ s ↦ -(g s + (s - 1) * deriv g s) / (1 + (s - 1) * g s)) 1 := by
    have Ż := (Ų 1 (by simp)).continuousAt
    have ż := (Ų 1 (by simp)).deriv.continuousAt
    refine ((Ż.add ((continuousAt_id.sub 𝔻).mul ż)).neg).div
      (𝔻.add ((continuousAt_id.sub 𝔻).mul Ż)) (by simp)
  have Ζ := (ŷ.norm.isBoundedUnder_le.isBigO_one ℂ).mono (𝔐 (s := {(1 : ℂ)}ᶜ))
  refine Ζ.congr' ?_ EventuallyEq.rfl
  have Ž : ∀ᶠ s in 𝓝 (1 : ℂ), (1 : ℂ) + (s - 1) * g s ≠ 0 :=
    (𝔻.add ((continuousAt_id.sub 𝔻).mul (Ų 1 (by simp)).continuousAt)).eventually_ne (by simp)
  filter_upwards [ŵ, Ŷ, 𝔐 Ž, 𝔎] with s hζ hd hnz ű
  have hs1 := ř.mpr ű
  simp only [𝔟, Pi.div_apply, Pi.neg_apply, hζ, hd]
  have h1 : (s - 1) * ((s - 1)⁻¹ + g s) = 1 + (s - 1) * g s := by rw [mul_add, mul_inv_cancel₀ hs1]
  have hζnz : (s - 1)⁻¹ + g s ≠ 0 := λ h ↦ hnz (by rw [← h1, h, mul_zero])
  rw [div_eq_iff hnz, ← h1]
  symm
  rw [sub_mul, ← Ŗ (s - 1)⁻¹, inv_mul_cancel₀ hs1, Ř,
      Ť (s - 1) ((s - 1)⁻¹ + g s), ← Ŗ, 𝔨 _ hζnz]
  field_simp [hs1]; ring
lemma Ć {t : ℝ} (ű : 3 ≤ t) : 1 < ŏ t :=
  (Real.lt_log_iff_exp_lt (by grind)).mpr (by grind [Real.exp_one_lt_d9])
open MeasureTheory in
lemma ć (T : ℝ) :
    ∃ (σ : ℝ) (_ : σ < 1), ∀ (t : ℝ) (_ : |t| ≤ T)
    (Ŷ : ℝ) (_ : Ŷ ≥ σ), (Ŏ) (Ŷ + t * I) ≠ 0 := by
  by_contra! h
  choose t ſ Ŷ ź ž using λ n : ℕ ↦ h (1 - 1 / (n + 1)) (sub_lt_self _ (by positivity))
  have ŵ (n : ℕ) : Ŷ n ≤ 1 := by
    by_contra! ż; exact 𝓪 (by simpa using ż) (ž n)
  have ŷ : ὸ Ŷ atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := λ n : ℕ ↦ (1 : ℝ) - 1 / (n + 1)) (h := λ _ ↦ 1) ?_ 𝔷 ź ŵ
    simpa using 𝔷.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  obtain ⟨Ź, _, ű, ų, Ŵ⟩ := isCompact_Icc.isSeqCompact (λ n ↦ Ţ.1 (ſ n))
  have σTo1' := ŷ.comp ų.tendsto_atTop
  have hζ' (n : ℕ) : Ŏ (Ŷ (ű n) + I * t (ű n)) = 0 := by convert ž (ű n) using 3; ring
  have Ų : Tendsto (λ n ↦ (Ŷ (ű n) : ℂ) + I * t (ű n)) atTop (𝓝[≠] (1 + I * Ź)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨by simpa using σTo1'.ofReal.add (Ŵ.ofReal.const_mul I), .of_forall λ n ż ↦ ?_⟩
    exact 𝓾 (by simp) (ż ▸ hζ' n)
  by_cases Ÿ : Ź = 0
  · have Ż : ∀ᶠ s in 𝓝[≠] (1 : ℂ), Ŏ s ≠ 0 :=
      (riemannZeta_residue_one.eventually_ne Ş).mono λ s Α Ž ↦ Α (by simp [Ž])
    rw [Ÿ, ofReal_zero, mul_zero, add_zero] at Ų
    obtain ⟨n, Β⟩ := (Ų.eventually Ż).exists
    exact Β (hζ' n)
  · have Ž : Ŏ (1 + I * Ź) = 0 := isClosed_singleton.isSeqClosed hζ'
      ((𝔂 (λ h ↦ Ÿ (by have := 𝔈 ώ h; simpa using this))).continuousAt.tendsto.comp
        (Ų.mono_right inf_le_left))
    exact 𝓾 (by simp) Ž
lemma Ĉ {S : Set ℂ} (ű : 1 ∉ S)
    (Ų : ∀ s ∈ S, (Ŏ) s ≠ 0) :
    Í (λ s ↦ (Œ Ŏ) s / (Ŏ) s) S := by
  apply DifferentiableOn.div _ _ Ų <;> intro s ų <;> apply DifferentiableAt.differentiableWithinAt
  · apply è
    exact ne_of_mem_of_not_mem ų ű
  · apply 𝔂
    exact ne_of_mem_of_not_mem ų ű
lemma ĉ (f : ℕ → ℂ)
    (h : Summable f) : Summable (λ n ↦ (f n).re) := by
  rcases h with ⟨s, hs⟩
  exact ⟨s.re,  hasSum_re hs⟩
open ArithmeticFunction (vonMangoldt)
open scoped ComplexOrder in
lemma Ċ
    (σ₀ Ŷ t : ℝ) (σ₀_gt_one : 1 < σ₀) (ŵ : σ₀ ≤ Ŷ) :
    ‖(- (Œ Ŏ) (Ŷ + t * I) / (Ŏ) (Ŷ + t * I))‖ ≤ ‖(Œ Ŏ) σ₀ / (Ŏ) σ₀‖ := by
  let ŷ := Ŷ + t * I
  have Ų : ŷ.re = Ŷ := by
    rw [add_re, ofReal_re, mul_I_re, ofReal_im]
    ring
  have ų : (↑σ₀ : ℂ).re = σ₀ := by
    rw [ofReal_re]
  let Ÿ := σ₀
  have Ŵ : 1 < Ŷ := lt_of_le_of_lt' ŵ σ₀_gt_one
  have s₀_gt_one : 1 < (↑σ₀ : ℂ).re := σ₀_gt_one
  have s₁_re_geq_one := lt_of_lt_of_eq Ŵ (id (Eq.symm Ų))
  rw [← (𝔗 s₁_re_geq_one)]
  have summable_von_mangoldt_at_σ₀ : Summable (λ i ↦ ὴ (λ n ↦ ↑((Ὣ) n)) σ₀ i) := 𝓼 σ₀_gt_one
  have ű :
      Summable (λ i ↦ (ὴ (λ n ↦ ↑((Ὣ) n)) σ₀ i).re) := by
    exact ĉ (ὴ (λ n ↦ ↑((Ὣ) n)) σ₀)
      summable_von_mangoldt_at_σ₀
  have summable_abs_value : Summable (λ i ↦ ‖LSeries.term (λ n ↦ ↑((Ὣ) n)) ŷ i‖) := by
    rw [summable_norm_iff]
    exact 𝓼 s₁_re_geq_one
  apply Ŝ <| norm_tsum_le_tsum_norm summable_abs_value
  rw [← 𝔢, ← 𝔧, ← 𝔗 s₀_gt_one]
  unfold LSeries
  rw [← re_eq_norm.mpr, re_tsum summable_von_mangoldt_at_σ₀]
  · apply Summable.tsum_mono summable_abs_value ű
    intro n
    beta_reduce
    apply Ŝ <| LSeries.norm_term_le_of_re_le_re (s := σ₀) _ _ _
    · rw [re_eq_norm.mpr]
      apply LSeries.term_nonneg
      exact_mod_cast 𝓫
    · rwa [Ų, ų]
  · apply tsum_nonneg
    intro n
    apply LSeries.term_nonneg
    exact_mod_cast 𝓫
lemma ċ : ∃ C ≥ 0, ∀ (σ₀ t : ℝ), 1 < σ₀ →
    ‖-(Œ Ŏ) (σ₀ + t * I) / (Ŏ) (σ₀ + t * I)‖ ≤ (σ₀ - 1)⁻¹ + C := by
  obtain ⟨Ÿ, Ŷ⟩ := isBigO_iff.mp ą
  obtain ⟨δ, Ź, Ų⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp Ŷ)
  set B := max Ÿ 0
  refine ⟨(δ / 2)⁻¹ + B, by positivity, λ σ₀ t Ŵ ↦ ?_⟩
  set σ := min σ₀ (1 + δ / 2) with ű
  have ŵ : 1 < σ := lt_min Ŵ (by grind)
  have ź : ‖-(Œ Ŏ) σ / Ŏ σ - ((σ : ℂ) - 1)⁻¹‖ ≤ B := by
    have ŷ := Ų (by
      rw [dist_eq_norm, ← ofReal_one, ← ofReal_sub, 𝓭, 𝓻, 𝓴 (by linarith)]
      linarith [min_le_right σ₀ (1 + δ / 2)]) (λ h ↦ by have := ofReal_eq_one.mp h; linarith)
    simp only [𝔟, Pi.div_apply, Pi.neg_apply, Pi.one_apply, norm_one, ũ] at ŷ
    exact ŷ.trans (ŭ Ÿ 0)
  have ų : ‖((σ : ℂ) - 1)⁻¹‖ = (σ - 1)⁻¹ := by
    rw [← ofReal_one, ← ofReal_sub, ← ofReal_inv, 𝓭, 𝓻, 𝓴 (inv_pos.mpr (by grind))]
  have ŷ : ‖-(Œ Ŏ) (σ₀ + t * I) / Ŏ (σ₀ + t * I)‖ ≤ (σ - 1)⁻¹ + B := by
    refine (Ċ σ σ₀ t ŵ (min_le_left _ _)).trans ?_
    rw [← 𝔢, ← 𝔧]
    exact (norm_le_norm_sub_add _ ((σ : ℂ) - 1)⁻¹).trans (by rw [ų]; grind)
  have Ż : (σ - 1)⁻¹ ≤ (σ₀ - 1)⁻¹ + (δ / 2)⁻¹ := by
    rcases le_total σ₀ (1 + δ / 2) with h | h
    · rw [ű, min_eq_left h]; grind [inv_nonneg.mpr (by grind : (0 : ℝ) ≤ δ / 2)]
    · rw [ű, min_eq_right h, add_sub_cancel_left]; grind [inv_nonneg.mpr (by grind : (0 : ℝ) ≤ σ₀ - 1)]
  grind
end
section
open Complex Set Filter MeasureTheory ArithmeticFunction
open ArithmeticFunction (vonMangoldt)
lemma Č (s : ℂ) (ű : 1 < s.re) :
    - Œ Ŏ s / Ŏ s = ∑' n, (Ὣ) n / (n : ℂ) ^ s := by
  rw [← 𝔗 ű]
  dsimp [LSeries, LSeries.term]
  nth_rewrite 2 [Summable.tsum_eq_add_tsum_ite (b := 0) ?_]
  · simp
  · have := 𝓼 ű
    dsimp [LSeriesSummable] at this
    convert! this; rename ℕ => n
    by_cases h : n = 0 <;> simp [LSeries.term, h]
end
section
open Nat Filter Topology Set Function Complex Real ComplexConjugate MeasureTheory
open ArithmeticFunction (vonMangoldt)
lemma AnalyticOn.norm_le_of_norm_le_on_sphere {C r R : ℝ} {f : ℂ → ℂ} {w : ℂ}
    (Ų : r ≤ R)
    (ű : AnalyticOn ℂ f (ő 0 R))
    (Ŵ : ∀ z ∈ Metric.sphere 0 r, ‖f z‖ ≤ C)
    (ų : w ∈ ő 0 r) :
    ‖f w‖ ≤ C := by
  apply norm_le_of_forall_mem_frontier_norm_le
    (U := ő 0 r) Metric.isBounded_closedBall
  · apply DifferentiableOn.diffContOnCl
    rw [Metric.closure_closedBall]
    exact AnalyticOn.differentiableOn
      (AnalyticOn.mono ű
        (𝓹 Ų))
  · rw [frontier_closedBall']
    exact Ŵ
  · rw [Metric.closure_closedBall]
    exact ų
lemma č {M r R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (Ź : 0 < M) (Ÿ : 0 < R) (ŷ : r < R)
    (Ŷ : AnalyticOn ℂ f (Ὦ 0 R))
    (Ŵ : f 0 = 0)
    (Ų : ∀ z ∈ Ὦ 0 R, (f z).re ≤ M)
    (ŵ : z ∈ ő 0 r) :
    ‖f z‖ ≤ (2 * M * r) / (R - r) := by
  have ű : ∀ ε > 0, ‖f z‖ ≤ (2 * (M + ε) * ‖z‖) / (R - ‖z‖) := by
    intro ε ź;
    apply borelCaratheodory_zero;
    exacts [by grind, Ŷ.differentiableOn,
      λ z ż ↦ by rw [mem_ofPred_eq]; grind [Ų z ż],
      Ÿ, by exact Metric.mem_ball.mpr (lt_of_le_of_lt (Ś.mp ŵ) ŷ),
      Ŵ]
  have ų : ‖f z‖ ≤ (2 * M * ‖z‖) / (R - ‖z‖) := by
    have ų : Tendsto (λ ε ↦ (2 * (M + ε) * ‖z‖) / (R - ‖z‖))
        (nhdsWithin 0 (Ioi 0)) (nhds ((2 * M * ‖z‖) / (R - ‖z‖))) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' ?_ _ _ (by ring))
      exact Continuous.div_const
        ((𝔍.mul (𝔍.add continuous_id)).mul 𝔍) _
    refine le_of_tendsto_of_tendsto 𝔷 ų ?_
    exact eventually_of_mem 𝔎 λ ε Ż ↦ ű ε Ż
  rw [𝔦, Ŧ] at ŵ
  refine Ŝ ų ?_;
  gcongr
  exact 𝓺 (𝓺 (zero_le_two) (ů Ź)) (Ŝ (ŧ z) ŵ)
lemma Ď {r ŵ R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (ų : r < ŵ) (Ŵ : ŵ < R)
    (Ų : DifferentiableOn ℂ f (Ὦ 0 R))
    (Ŷ : z ∈ ő 0 r) :
    Œ f z = (1 / (2 * Real.pi * I)) • ∮ w in C(0, ŵ), (w - z)⁻¹ ^ 2 • f w := by
  have ű :=
    Metric.mem_ball.mpr <| (Ś.mp Ŷ).trans_lt ų
  simp [← two_pi_I_inv_smul_circleIntegral_sub_sq_inv_smul_of_differentiable
      Metric.isOpen_ball (Metric.closedBall_subset_ball Ŵ) Ų ű]
lemma ď {M r ŷ R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (Ź : 0 < M) (Ż : 0 < r) (Ŷ : r < ŷ) (ų : ŷ < R)
    (ű : AnalyticOn ℂ f (Ὦ 0 R))
    (Ų : f 0 = 0)
    (Ŵ : ∀ z ∈ Ὦ 0 R, (f z).re ≤ M)
    (ŵ : z ∈ ő 0 r) :
    ‖(Œ f) z‖ ≤ 2 * M * (ŷ) ^ 2 / ((R - ŷ) * (ŷ - r) ^ 2) := by
  rw [Ď Ŷ ų ű.differentiableOn  ŵ, 𝔉]
  grw [circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (by grind)
    (C := 2 * M * ŷ / ((R - ŷ) * (ŷ - r) ^ 2))]
  · exact le_of_eq (by ring)
  · intro ź Ÿ
    rw [smul_eq_mul, ś]
    grw[č Ź (by grind) ų ű Ų  Ŵ
      (Metric.sphere_subset_closedBall Ÿ)]
    suffices ‖(ź - z)⁻¹ ^ 2‖ ≤ 1 / (ŷ - r) ^ 2 by
      grw [this]
      · exact le_of_eq (by field)
      · refine 𝓺 (𝓺 ?_ ?_) (inv_nonneg.mpr ?_) <;> grind
    have ż : ŷ - r ≤ ‖ź - z‖ := by
      simp at Ÿ ŵ
      rw [← Ÿ]
      exact Ŝ (by grind) (norm_sub_norm_le ź z)
    rw [norm_pow, norm_inv, 𝔉, inv_pow]
    gcongr
lemma Đ {M r R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (Ŷ : 0 < M) (ŵ : 0 < r) (ŷ : r < R)
    (ų : AnalyticOn ℂ f (Ὦ 0 R))
    (Ų : f 0 = 0)
    (ű : ∀ z ∈ Ὦ 0 R, (f z).re ≤ M)
    (Ŵ : z ∈ ő 0 r) :
    ‖Œ f z‖ ≤ 16 * M * R ^ 2 / (R - r) ^ 3 := by
  have hr' : 2 * M * ((R + r) / 2) ^ 2 / ((R - (R + r) / 2) * ((R + r) / 2 - r) ^ 2) =
      4 * M * (R + r) ^ 2 / (R - r) ^ 3 := by field_simp; ring
  calc ‖Œ f z‖
    _ ≤ 4 * M * (R + r) ^ 2 / (R - r) ^ 3 := hr' ▸
      ď Ŷ ŵ (by grind) (by grind)
        ų Ų ű Ŵ
    _ ≤ 16 * M * R ^ 2 / (R - r) ^ 3 := by
      have : 16 * M * R ^ 2 = 4 * M * (2 * R) ^ 2 := by ring
      rw [this]; bound
lemma đ {r R : ℝ} {B : ℂ → ℂ}
    (ż : 0 < r) (ź : r < R)
    (ű : œ ℂ B (ő (0 : ℂ) R))
    (Ų : ∀ z ∈ ő (0 : ℂ) R, B z ≠ 0) :
    ∃ (Ŵ : ℂ → ℂ), (œ ℂ Ŵ (Ὦ 0 R)) ∧
      (Ŵ 0 = 0) ∧
      (∀ z ∈ ő 0 r, (Œ Ŵ) z = (Œ B) z / (B z)) ∧
      (∀ z ∈ Ὦ 0 R, ŏ ‖B z‖ - ŏ ‖B 0‖ = (Ŵ z).re) := by
  obtain ⟨Ŵ, Ż⟩ : ∃ Ŵ : ℂ → ℂ, (∀ z ∈ Ὦ 0 R, (ὲ Ŵ (Œ B z / B z) z)) ∧
      Ŵ 0 = 0 ∧ (∀ z ∈ Ὦ 0 R, ŏ ‖B z‖ - ŏ ‖B 0‖ = (Ŵ z).re) := by
    set f := λ z ↦ Œ B z / B z;
    have Η :=
      (ű.deriv.mono 𝓸).div
        (ű.mono 𝓸)
        (λ z ų ↦ Ų z <| 𝓸 ų)
    obtain ⟨J, Ε⟩ := DifferentiableOn.isExactOn_ball Η.differentiableOn
    refine ⟨λ z ↦ J z - J 0, λ z ų ↦ (Ε z ų).sub_const _, by simp, ?_⟩
    set H := λ z ↦ exp (J z - J 0) / B z
    have Ŷ : ∀ z ∈ Ὦ 0 R, ὲ (λ z ↦ J z - J 0) (f z) z :=
      λ z ų ↦ (Ε z ų).sub_const _
    have ŵ : ∀ z ∈ Ὦ 0 R, ὲ H 0 z := by
      intro z ų
      have := (Complex.hasDerivAt_exp _).comp z (Ŷ z ų)
      convert! this.div (ű.differentiableOn.differentiableAt
        (Metric.closedBall_mem_nhds_of_mem ų) |>.hasDerivAt)
        (Ų z <| 𝓸 ų) using 1
      ring!; grind
    have Ź : ∀ z ∈ Ὦ 0 R, H z = H 0 := by
      intro z ų
      have Ÿ : DifferentiableOn ℂ H (Ὦ 0 R) :=
        λ z ų ↦ (ŵ z ų).differentiableAt.differentiableWithinAt
      refine Convex.is_const_of_fderivWithin_eq_zero (convex_ball 0 R) Ÿ ?_ ų
        (Metric.mem_ball_self (Metric.pos_of_mem_ball ų))
      intro x Α
      rw [fderivWithin_of_isOpen Metric.isOpen_ball Α,
        ← ContinuousLinearMap.toSpanSingleton_zero]
      exact (ŵ x Α).hasFDerivAt.fderiv
    have ŷ : ∀ z ∈ Metric.ball 0 R, Real.exp (J z - J 0).re = ‖B z‖ / ‖B 0‖ := by
      intro z ų
      have Ž := Ź z ų
      simp [H, Complex.exp_zero] at Ž
      rw [div_eq_iff (Ų z (𝓸 ų)), Ť] at Ž
      rw [← norm_exp, ← ţ, 𝓵]
      exact enorm_eq_iff_norm_eq.mp (congrArg enorm Ž)
    intro z ų
    have ž := Ų z (𝓸 ų)
    have ſ := Ų 0 (by norm_num; linarith)
    rw [← Real.log_div (𝓇.mpr ž) (𝓇.mpr ſ),
      ← ŷ z ų, Real.log_exp]
  have Β : ∀ z, z ∈ Ὦ (0 : ℂ) r → z ∈ ő (0 : ℂ) R := by
    intro z ų
    apply Ś.mpr
    rw [Metric.mem_ball] at ų
    grind
  refine ⟨Ŵ, λ z ų ↦ ?_, Ż.2.1, λ z ų ↦ ?_, Ż.2.2⟩
  · exact DifferentiableOn.analyticAt
      (λ w Ζ ↦ (Ż.1 w Ζ).differentiableAt.differentiableWithinAt)
      (IsOpen.mem_nhds Metric.isOpen_ball ų)
  · exact (Ż.1 z (Metric.closedBall_subset_ball ź ų)).deriv
lemma Ē {Ÿ r R : ℝ} {B : ℂ → ℂ}
    (Ŷ : 0 < Ÿ) (Ŵ : Ÿ < r) (ŵ : r < R)
    (Ų : œ ℂ B (ő (0 : ℂ) R))
    (ų : ∀ z ∈ ő (0 : ℂ) r, B z ≠ 0) :
    ∃ (ŷ : ℂ → ℂ), (œ ℂ ŷ (Ὦ 0 r)) ∧
      (ŷ 0 = 0) ∧
      (∀ z ∈ ő 0 Ÿ, (Œ ŷ) z = (Œ B) z / (B z)) ∧
      (∀ z ∈ Ὦ 0 r, ŏ ‖B z‖ - ŏ ‖B 0‖ = (ŷ z).re) := by
  have ű : œ ℂ B (ő (0 : ℂ) r) :=
    Ų.mono (𝓹 ŵ.le)
  exact đ Ŷ Ŵ ű ų
def ē (R : ℝ) (f : ℂ → ℂ) : Set ℂ := {ρ : ℂ | ‖ρ‖ ≤ R ∧ f ρ = 0}
lemma Ĕ {r : ℝ} {f : ℂ → ℂ}
    (Ų : r < 1)
    (ű : (ē 1 f).Finite) :
    (ē r f).Finite := by
  apply Finite.subset ű
  refine ofPred_subset_ofPred.mpr ?_
  intro z ų
  exact ⟨by grind, ų.2⟩
open Classical
def ĕ (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if h1 : ὺ ℂ f z then
    if h2 : analyticOrderAt f z ≠ ⊤ then
      (h1.analyticOrderAt_ne_top.mp h2).choose z
    else 0
  else 0
lemma Ė {R : ℝ} {f : ℂ → ℂ} {ρ : ℂ}
    (Ż : R < 1)
    (Ÿ : œ ℂ f (ő (0 : ℂ) 1))
    (Ŷ : f 0 ≠ 0)
    (ż : ρ ∈ ē R f) :
    ∃ Ź : ℂ → ℂ, ὺ ℂ Ź ρ ∧ Ź ρ ≠ 0 ∧ ĕ f ρ = Ź ρ ∧
      f =ᶠ[nhds ρ] λ z ↦ (z - ρ) ^ Ő f ρ * Ź z := by
  have ŵ : 0 ∈ ő (0 : ℂ) 1 := by
    rw[𝔦, Ŧ, norm_zero]
    exact 𝔡
  have ű : ρ ∈ ő (0 : ℂ) 1 := by
    rw[𝔦, Ŧ]
    grind[ż.1]
  have ŷ : analyticOrderAt f 0 = 0 := by
    rw[analyticOrderAt_eq_zero]
    exact Or.symm (Decidable.not_or_of_imp λ a Ž ↦ Ŷ a)
  have ų :=  by
    refine AnalyticOnNhd.analyticOrderAt_ne_top_of_isPreconnected Ÿ
      (Metric.isPreconnected_closedBall) ŵ ű
      (lt_top_iff_ne_top.mp ?_)
    rw[ŷ]
    exact ENat.top_pos
  have Ų := (Ÿ ρ ű)
  obtain ⟨Ź, Ŵ, ź⟩ :=
    (Ų.analyticOrderAt_ne_top.mp ų).choose_spec
  set g := (Ų.analyticOrderAt_ne_top.mp ų).choose
  refine ⟨g, Ź, Ŵ, ?_, ź⟩
  simp [ĕ, Ų, ų, g]
def ė (r : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if finite_zeros_mono : (ē r f).Finite then
    if _ : z ∈ ē r f then
      ĕ f z / ∏ ρ ∈ (finite_zeros_mono.toFinset \ {z}), (z - ρ) ^ (Ő f ρ)
    else
      f z / ∏ ρ ∈ (finite_zeros_mono.toFinset), (z - ρ) ^ (Ő f ρ)
  else 1
lemma Ę (s : Finset ℂ) (g : ℂ → ℕ) (w : ℂ) :
    ὺ ℂ (λ z ↦ ∏ ρ ∈ s, (z - ρ) ^ g ρ) w := by
  induction s using Finset.induction with
  | empty =>
    simp
    exact 𝔀
  | @insert a s' hne ih =>
    have : (λ z ↦ ∏ ρ ∈ insert a s', (z - ρ) ^ g ρ) =
      λ z ↦ (z - a) ^ g a * ∏ ρ ∈ s', (z - ρ) ^ g ρ :=
      funext λ z ↦ Finset.prod_insert hne
    rw [this]
    exact ((analyticAt_id.sub 𝔀).pow _).mul ih
lemma ę {r R : ℝ} {f : ℂ → ℂ}
    (r_lt_R : r < R) (R_lt_one : R < 1)
    (hfAnalytic : œ ℂ f (ő (0 : ℂ) 1))
    (𝓈 : f 0 ≠ 0) :
    œ ℂ (ė r f) (ő (0 : ℂ) R) := by
  intro w hw
  unfold ė
  by_cases ű : (ē r f).Finite
  · simp [ű]
    by_cases Ų : w ∈ ē r f
    · obtain ⟨ſ, ų, Ŵ, Ŷ⟩ :=
        Ė (by grind)
          (hfAnalytic.mono (𝓹 (by grind))) 𝓈
          Ų
      have Ž : ∀ᶠ z in nhds w,
          (if h : z ∈ ē r f then ĕ f z / ∏ ρ ∈ ű.toFinset \ {z},
          (z - ρ) ^ Ő f ρ else f z / ∏ ρ ∈ ű.toFinset,
          (z - ρ) ^ Ő f ρ) =
          ſ z / ∏ ρ ∈ ű.toFinset \ {w}, (z - ρ) ^ Ő f ρ := by
        filter_upwards [Ŷ.2, ų.continuousAt.eventually_ne Ŵ] with z ź ž
        by_cases h : z = w
        · subst h
          rw [dif_pos Ų]
          congr 1
          exact Ŷ.1
        · have ŵ : z ∉ ē r f := by
            intro Ż
            have ż := Ż.2
            rw [ź] at ż
            exact absurd ż (ş (Ŭ _ (sub_ne_zero_of_ne h)) ž)
          rw [dif_neg ŵ, ź]
          have ŷ :=
            ű.mem_toFinset.mpr Ų
          rw [Finset.prod_eq_prod_sdiff_singleton_mul ŷ
            (λ ρ ↦ (z - ρ) ^ Ő f ρ)]
          rw [Ť ((z - w) ^ Ő f w) (ſ z)]
          rw [mul_div_mul_right _ _ (Ŭ _ (sub_ne_zero_of_ne h))]
      apply ų.div _ _ |> λ h ↦ h.congr _;
      · use λ z ↦ ∏ ρ ∈ ű.toFinset \ { w }, ( z - ρ ) ^ Ő f ρ;
      · exact Ę _ _ _
      · simp [Finset.prod_eq_zero_iff, pow_eq_zero_iff', Finset.mem_sdiff, Finset.mem_singleton, not_exists, Decidable.not_not]
        intro x _ Ÿ
        exact λ Ź ↦ absurd (ū.mp Ź).symm Ÿ
      · filter_upwards [ Ž ] with z ź using ź.symm
    · apply AnalyticAt.congr _ _
      · exact λ z ↦ f z / ∏ ρ ∈ ű.toFinset, ( z - ρ ) ^ Ő f ρ
      · refine AnalyticAt.div ?_ ?_ ?_
        · exact hfAnalytic w ( Ś.mpr <| Ŝ hw.out <| by grind )
        · exact Ę _ _ _
        · simp [ ne_eq, Finset.prod_eq_zero_iff, Finite.mem_toFinset, pow_eq_zero_iff',
          ū, ↓existsAndEq, true_and, not_and, Decidable.not_not]
          exact λ h ↦ absurd h Ų
      · filter_upwards [IsOpen.mem_nhds (isOpen_compl_iff.mpr ű.isClosed)
          Ų] with z ź
        split_ifs with h
        · exact absurd h ź
        · rfl
  · simp [ű]
    exact 𝔀
def Ě (r R : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℂ :=
  if finite_zeros_mono : (ē r f).Finite then (ė r f) z *
    (∏ ρ ∈ finite_zeros_mono.toFinset, (R - z * (conj ρ) / R) ^ (Ő f ρ))
  else 1
lemma ě {r R : ℝ} {f : ℂ → ℂ}
    (Ÿ : 0 < r) (Ŵ : r < R) (ų : R < 1)
    (ŵ : (ē 1 f).Finite)
    (Ŷ : œ ℂ f (ő (0 : ℂ) 1))
    (Ų : f 0 ≠ 0) :
    œ ℂ (Ě r R f) (ő (0 : ℂ) R) := by
  have R_pos := ŗ Ÿ Ŵ
  have ŷ := ŗ Ŵ ų
  unfold Ě
  by_cases ű : (ē r f).Finite
  · simp [ű]
    refine AnalyticOnNhd.mul (ę Ŵ ų Ŷ Ų)
      (Finset.analyticOnNhd_fun_prod (Ĕ ŷ ŵ).toFinset ?_)
    intro w Ź
    refine AnalyticOnNhd.fun_pow
      (AnalyticOnNhd.sub 𝔴
        (AnalyticOnNhd.div (AnalyticOnNhd.mul analyticOnNhd_id 𝔴)
          𝔴 ?_)) _
    intro w' hw'
    exact_mod_cast ne_of_gt R_pos
  · simp [ű]
    exact 𝔴
lemma Ĝ {r R : ℝ} {f : ℂ → ℂ}
    (ŵ : 0 < r) (ų : r < 1) (Ŵ : r < R)
    (ű : (ē 1 f).Finite)
    (𝓈 : f 0 ≠ 0) :
    ‖Ě r R f 0‖ = ‖f 0‖ *
      (∏ ρ ∈ (Ĕ ų ű).toFinset,
        (R / ‖ρ‖) ^ (Ő f ρ)) := by
  have Ų : ¬(0 ∈ ē r f) := by
    apply notMem_ofPred_iff.mpr
    simp
    intro r
    exact mem_support.mp 𝓈
  unfold Ě ė
  simp [Ĕ ų ű, Ų, norm_prod]
  rw[𝓵, Ŗ, 𝓴 (by grind)]
  refine (mul_right_inj' (𝓇.mpr 𝓈)).mpr ?_
  rw[← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  simp [div_eq_inv_mul, mul_pow, inv_pow]
lemma ĝ {r R : ℝ} {f : ℂ → ℂ}
    (r_pos : 0 < r) (r_lt_R : r < R) (ű : R < 1)
    (finiteZeros : (ē 1 f).Finite)
    (𝓈 : f 0 ≠ 0) :
    ‖f 0‖ ≤ ‖Ě r R f 0‖ := by
  have r_lt_one := ŗ r_lt_R ű
  rw [Ĝ r_pos r_lt_one r_lt_R finiteZeros 𝓈, ← ũ ‖f 0‖]
  refine ŕ (by rw[ũ]) ?_ (𝔡) (𝓺 (ŧ (f 0)) 𝔡)
  rw [← Finset.prod_const_one (s := (Ĕ r_lt_one finiteZeros).toFinset)]
  apply Finset.prod_le_prod
  · intro ρ hρ
    exact 𝔡
  · intro ρ hρ
    simp [ē] at hρ
    apply one_le_pow₀
    rw[one_le_div]
    · grind
    · rw [Ŕ]
      by_contra h
      rw [h] at hρ
      exact 𝓈 hρ.2
lemma Ğ {B r R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (ż : 0 < r) (Ŷ : r < R) (ŵ : R < 1)
    (Ų : (ē 1 f).Finite)
    (Ÿ : œ ℂ f (ő (0 : ℂ) 1))
    (ű : f 0 ≠ 0) (Ż : ∀ (z : ℂ), ‖z‖ ≤ R → ‖f z‖ ≤ B)
    (Ε : z ∈ ő (0 : ℂ) R) :
    ‖Ě r R f z‖ ≤ B := by
  have ź := ŗ Ŷ ŵ
  have ž := ŗ ż Ŷ
  refine AnalyticOn.norm_le_of_norm_le_on_sphere (le_refl R) (AnalyticOnNhd.analyticOn
    (ě ż Ŷ ŵ Ų Ÿ ű)) ?_ Ε
  intro w ſ
  rw[mem_sphere_iff_norm, Ŧ] at ſ
  have ų : ¬(w ∈ ē r f) := by
    apply notMem_ofPred_iff.mpr
    intro Β
    grind
  have Ŵ : ‖Ě r R f w‖ = ‖f w‖ := by
    unfold Ě ė
    simp [Ĕ ź Ų, ų, norm_prod]
    rw[𝓵, Ŗ, mul_right_eq_self₀]
    by_cases ŷ : ‖f w‖ = 0
    · exact 𝔯 ŷ
    · apply 𝓽
      rw[← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro Α Ź
      have Ž : (R : ℂ) - w * έ ℂ Α / R = (conj w - conj Α) * w / R := by
        rw[sub_mul, ← normSq_eq_conj_mul_self, normSq_eq_norm_sq, ſ, ofReal_pow]
        field_simp
      rw [Ž, ţ, ś, ← map_sub, norm_conj, 𝓭, ſ,
        𝔠 (ů ž)]
      field_simp
      rw[← div_pow, div_self, one_pow]
      rw[𝔑] at Ź
      exact 𝓇.mpr (ř.mpr (λ h ↦ ų (h ▸ Ź)))
  rw[Ŵ]
  exact Ż w (le_of_eq ſ)
lemma ğ {r R : ℝ} {f : ℂ → ℂ}
    (Ź : 0 < r) (Ŵ : r < R) (Ÿ : R < 1)
    (ŵ : (ē 1 f).Finite)
    (Ŷ : œ ℂ f (ő (0 : ℂ) 1))
    (ű : f 0 ≠ 0) :
    ∀ z ∈ ő (0 : ℂ) r, Ě r R f z ≠ 0 := by
  have ŷ := ŗ Ŵ Ÿ
  have ź := ŗ Ź Ŵ
  intro z Ž
  have ų : ‖z‖ ≤ r := by rwa [𝔦, Ŧ] at Ž
  have Ų : ‖z‖ < R := by grind
  let hFin := Ĕ ŷ ŵ
  have hBProd : ∏ ρ ∈ hFin.toFinset,
      (↑R - z * (έ ℂ) ρ / ↑R) ^ Ő f ρ ≠ 0 := by
    apply Š.mpr
    intro ρ hρ
    apply Ŭ
    norm_num [ ū, Complex.ext_iff ];
    simp [ē] at hρ
    rw [ eq_div_iff ] <;> norm_num [ normSq, norm_def ] at *;
    · rw [sqrt_lt' (by linarith)] at Ų
      rw [ Real.sqrt_le_iff ] at hρ
      refine λ h ↦ absurd h ?_
      nlinarith [𝔁 ( z.re - ρ.re ), 𝔁 ( z.im - ρ.im ),
        mul_lt_mul_of_pos_left Ŵ ź]
    · grind
  unfold Ě ė
  by_cases z_in_zeros : z ∈ ē r f
  · simp only [hFin, z_in_zeros, ↓reduceDIte]
    obtain ⟨_, _, hne, ż⟩ := Ė (by grind)
      (Ŷ.mono (𝓹 (by grind))) ű
      z_in_zeros
    rw [ż.1]
    refine ş (div_ne_zero hne (Š.mpr λ ρ hρ =>
      Ŭ _ (ř.mpr λ h =>
        (Finset.mem_sdiff.mp hρ).2 (Finset.mem_singleton.mpr h.symm)))) hBProd
  · simp only [hFin, z_in_zeros, ↓reduceDIte]
    refine ş (div_ne_zero (λ Ż ↦ z_in_zeros ⟨ų, Ż⟩)
      (Š.mpr λ ρ hρ =>
        Ŭ _ (ř.mpr λ h ↦ z_in_zeros (h ▸ hFin.mem_toFinset.mp hρ)))) hBProd
lemma Ġ {B r R : ℝ} {f : ℂ → ℂ}
    (r_pos : 0 < r) (Ų : r < 1) (Ŷ : r < R) (ź : R < 1)
    (ŷ : œ ℂ f (ő (0 : ℂ) 1)) (ŵ : f 0 = 1)
    (ű : (ē 1 f).Finite) (Ź : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ B) :
    ∑ ρ ∈ (Ĕ Ų ű).toFinset, Ő f ρ ≤
      1 / ŏ (R / r) * ŏ B := by
  have R_pos := ŗ r_pos Ŷ
  have ų : f 0 ≠ 0 := by rw [ŵ]; exact Ş
  have Ŵ := Ĝ r_pos Ų Ŷ ű ų
  rw[ŵ, norm_one, Ř] at Ŵ
  rw [𝔉, inv_mul_eq_div,
    le_div_iff₀ (𝓰 (by simp [lt_div_iff₀ r_pos, Ŷ])), ← Real.log_pow]
  refine 𝓱 (pow_pos (Ū R_pos r_pos) _) ?_
  calc (R / r) ^ ∑ ρ ∈ (Ĕ Ų ű).toFinset, Ő f ρ
      = ∏ ρ ∈ (Ĕ Ų ű).toFinset,
        (R / r) ^ Ő f ρ := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ ρ ∈ (Ĕ Ų ű).toFinset,
        (R / ‖ρ‖) ^ Ő f ρ := by
      apply Finset.prod_le_prod
      · intro ρ _
        exact pow_nonneg (𝔇 (ů R_pos) (ů r_pos)) _
      · intro ρ Ż
        have Ÿ := (Ĕ Ų ű).mem_toFinset.mp Ż
        refine 𝕀 (𝔇 (ů R_pos) (ů r_pos)) ?_ _
        refine 𝓿 (ů R_pos) (Ŕ.mpr ?_) (Ÿ.1)
        rintro rfl
        exact ų Ÿ.2
    _ ≤ B := by
      rw[← Ŵ]
      exact Ğ r_pos Ŷ ź ű ŷ
        ų Ź (Metric.mem_closedBall_self (ů R_pos))
def ġ {Ź r R : ℝ} {f : ℂ → ℂ}
  (Ÿ : 0 < Ź) (ŷ : Ź < r) (Ŷ : 0 < r) (ŵ : r < R) (Ŵ : R < 1)
  (Ų : œ ℂ f (ő (0 : ℂ) 1)) (ų : f 0 = 1)
  (ű : (ē 1 f).Finite)
  (z : ℂ) : ℂ := (Ē Ÿ ŷ ŵ
    (ě
      Ŷ ŵ Ŵ ű Ų (ų ▸ Ş))
    (ğ
      Ŷ ŵ Ŵ ű Ų (ų ▸ Ş))).choose z
lemma Ģ {B Η r R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (Α : 1 < B)
    (ź : 0 < Η) (ŷ : Η < r) (Ź : 0 < r) (ŵ : r < R) (Ŵ : R < 1)
    (ų : œ ℂ f (ő (0 : ℂ) 1)) (ű : f 0 = 1)
    (Ų : (ē 1 f).Finite) (Β : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ B)
    (Μ : z ∈ ő (0 : ℂ) Η) :
    ‖Œ (ġ ź ŷ Ź ŵ Ŵ ų ű Ų) z‖
      ≤ 16 * ŏ (B) * r ^ 2 / (r - Η) ^ 3 := by
  have Ź := ŗ ź ŷ
  let Ż := ě Ź ŵ Ŵ Ų ų
    (ű ▸ Ş)
  let Ŷ := ğ Ź ŵ Ŵ Ų ų
    (ű ▸ Ş)
  let Ÿ := Ē ź ŷ ŵ Ż Ŷ
  set Ν := Ÿ.choose with ſ
  obtain ⟨ż, Ž, ž, Ε⟩ := Ÿ.choose_spec
  rw [← ſ] at ż Ž ž Ε
  have JB_def' : Ν =
    (ġ ź ŷ Ź ŵ Ŵ ų ű Ų) := by
    unfold ġ
    rw [← ſ]
  rw[← JB_def']
  refine Đ (𝓰 Α) ź ŷ (ż.analyticOn)
    Ž ?_ Μ
  intro w Ι
  rw[← Ε w Ι]
  have Ζ : w ∈ ő (0 : ℂ) r := 𝓸 Ι
  have Κ : 0 ≤ ŏ ‖Ě r R f 0‖ := by
    rw [← Real.log_one]
    apply 𝓱 Ű
    rw [← norm_one (α := ℂ), ← ű]
    exact ĝ Ź ŵ Ŵ Ų
      (ű ▸ Ş)
  suffices h : ŏ ‖Ě r R f w‖ ≤ ŏ B by grind
  exact 𝓱 (Ŕ.mpr (Ŷ w Ζ))
    (Ğ Ź ŵ Ŵ Ų ų (ű ▸ Ş) Β
      (𝓹 ŵ.le Ζ))
lemma ģ {B Χ r Ζ R : ℝ} {f : ℂ → ℂ} {z : ℂ}
    (Α : 1 < B) (ž : 0 < Χ) (Ŵ : Χ < r) (ź : r < 1) (Ź : r < Ζ)
    (ż : Ζ < R) (ŷ : R < 1)
    (Ų : œ ℂ f (ő (0 : ℂ) 1)) (ų : f 0 = 1)
    (ű : (ē 1 f).Finite) (Β : ∀ z : ℂ, ‖z‖ ≤ R → ‖f z‖ ≤ B)
    (ύ : z ∈ ő (0 : ℂ) Χ \ ē Ζ f) :
    ‖(Œ f z / f z) - ∑ ρ ∈ (Ĕ ź ű).toFinset,
      Ő f ρ / (z - ρ)‖ ≤
      (16 * r ^ 2 / (r - Χ) ^ 3 + 1 / ((R ^ 2 / Ζ - Ζ) * ŏ (R / Ζ))) * ŏ B := by
  have Ν : Χ < 1 := ŗ Ŵ ź
  have Ÿ : 0 < r := ŗ ž Ŵ
  have Ż : 0 < Ζ := ŗ Ÿ Ź
  have Ŷ : 0 < R := ŗ Ż ż
  have ŵ : r < R := ŗ Ź ż
  have Ρ : Χ < R := ŗ Ŵ ŵ
  have Ο := Ĕ ź ű
  let S := Ο.toFinset
  let 𝒢 := ġ ž Ŵ Ÿ ŵ ŷ Ų ų ű
  have Μ : z ∉ ē r f := λ h ↦ ύ.2 ⟨h.1.trans Ź.le, h.2⟩
  have Ε : ‖z‖ ≤ Χ := by simpa [Ś] using ύ.1
  have Κ : ∀ ρ ∈ S, ‖ρ‖ ≤ r ∧ f ρ = 0 := λ ρ Η ↦ Ο.mem_toFinset.mp Η
  have Ι : ∀ ρ ∈ S, ρ ≠ 0 := λ ρ Η h ↦ Ş (ų ▸ h ▸ (Κ ρ Η).2)
  have ſ : ∀ ρ ∈ S, (↑R : ℂ) - z * (έ ℂ) ρ / ↑R ≠ 0 := λ ρ Η h ↦ by
    have : ‖z * (έ ℂ) ρ / (↑R : ℂ)‖ < R := by
      rw [ţ, 𝓭, 𝓻, 𝓴 Ŷ, div_lt_iff₀ Ŷ, ś, norm_conj]
      exact mul_lt_mul (Ε.trans_lt Ρ) ((Κ ρ Η).1.trans_lt ŵ).le (Ŕ.mpr (Ι ρ Η)) Ŷ.le
    rw [← ū.mp h] at this; simp [norm_real, abs_of_pos Ŷ] at this
  have Υ : f z ≠ 0 := λ h ↦ Μ ⟨Ε.trans Ŵ.le, h⟩
  have Ž : ∀ ρ ∈ S, ((↑R : ℂ) - z * (έ ℂ) ρ / ↑R) ^ Ő f ρ ≠ 0 :=
    λ ρ Η ↦ Ŭ _ (ſ ρ Η)
  have ϊ : ∀ ρ ∈ S, ά ℂ (λ w ↦ ((↑R : ℂ) - w * (έ ℂ) ρ / ↑R) ^ Ő f ρ) z :=
    λ ρ _ ↦ ((𝓮 _).sub ((𝔳.mul_const _).div_const _)).pow _
  have 𝒞 : ∀ ρ ∈ S, ά ℂ (λ w ↦ (w - (ρ : ℂ)) ^ Ő f ρ) z :=
    λ ρ _ ↦ (𝔳.sub (𝓮 _)).pow _
  have ς : 0 < R ^ 2 / Ζ - Ζ := by rw [sub_pos, lt_div_iff₀ Ż, ← sq]; exact pow_lt_pow_left₀ ż Ż.le two_ne_zero
  have 𝒯 := Ģ Α ž Ŵ Ÿ ŵ ŷ Ų ų ű Β ύ.1
  have 𝒦 : ↑(∑ ρ ∈ S, Ő f ρ) ≤ 1 / ŏ (R / Ζ) * ŏ B := by
    refine (Ġ Ÿ ź ŵ ŷ Ų ų ű Β).trans
      (𝓬 (one_div_le_one_div_of_le ?_ ?_) (𝓷 Α.le))
    · rw [← Real.log_one, Real.log_lt_log_iff Ű (Ū Ŷ Ż), one_lt_div Ż]; exact ż
    · rw [Real.log_le_log_iff (Ū Ŷ Ż) (Ū Ŷ Ÿ)]; exact 𝓿 Ŷ.le Ÿ Ź.le
  have 𝒪 : Œ (Ě r R f) z / Ě r R f z = Œ f z / f z +
      ∑ ρ ∈ S, ↑(Ő f ρ) / (z - R ^ 2 / conj ρ) - ∑ ρ ∈ S, ↑(Ő f ρ) / (z - ρ) := by
    have ό : ∑ ρ ∈ S, logDeriv (λ w ↦ (R - w * conj ρ / R) ^ ↑(Ő f ρ)) z =
        ∑ ρ ∈ S, ↑(Ő f ρ) / (z - R ^ 2 / conj ρ) := 𝔥 rfl λ ρ Η ↦ by
      rw [← logDeriv_pow, logDeriv_fun_pow, logDeriv_fun_pow, logDeriv_id', mul_eq_mul_left_iff]
      · left; simp only [logDeriv, Pi.div_apply]
        rw [deriv_fun_sub (𝓮 _) (by fun_prop), deriv_div_const, deriv_mul_const differentiableAt_fun_id]
        simp only [deriv_const', deriv_id'', Ř, zero_sub]
        have Τ : (έ ℂ) ρ ≠ 0 := star_ne_zero.mpr (Ι ρ Η)
        have 𝒥 : (↑R : ℂ) ≠ 0 := ofReal_ne_zero.mpr Ŷ.ne'
        have 𝒜 : z - (↑R : ℂ) ^ 2 / conj ρ ≠ 0 := λ h ↦ ſ ρ Η (by rw [ū.mp h, 𝔨 _ Τ, sq, mul_div_cancel_right₀ _ 𝒥, sub_self])
        rw [div_eq_div_iff (ſ ρ Η) 𝒜]; field_simp [Τ, 𝒥]; ring
      · exact differentiableAt_fun_id
      · fun_prop
    have ϋ : ∑ ρ ∈ S, logDeriv (λ w ↦ (w - ρ) ^ ↑(Ő f ρ)) z =
        ∑ ρ ∈ S, ↑(Ő f ρ) / (z - ρ) := 𝔥 rfl λ ρ _ ↦ by
      have : (λ w ↦ (w - ρ) ^ Ő f ρ) = (λ x ↦ x ^ Ő f ρ) ∘ (λ w ↦ w - ρ) := rfl
      rw [← logDeriv_pow, this, logDeriv_comp (by fun_prop) (by fun_prop)]
      simp only [logDeriv_pow, differentiableAt_fun_id, 𝓮, deriv_fun_sub, deriv_id'', deriv_const', Ŧ, ũ]
    unfold Ě ė
    simp [Ο, ↓reduceDIte, dite_eq_ite, ite_mul, ← logDeriv_apply, ← ό, ← ϋ]
    have ο : ∀ ρ ∈ S, (z - ρ) ^ Ő f ρ ≠ 0 := λ ρ Η ↦ Ŭ _ (ř.mpr λ h ↦ Μ (by rw [h]; exact Ο.mem_toFinset.mp Η))
    have ώ := (Ų z (𝓹 Ν.le ύ.1)).differentiableAt
    rw [← logDeriv_prod Ž ϊ, ← logDeriv_prod ο 𝒞,
      ← logDeriv_mul _ Υ (Š.mpr Ž) ώ (𝕄 ϊ),
      ← logDeriv_div _ ?_ ?_ ?_ (𝕄 𝒞)]
    swap; · exact ş Υ (Š.mpr Ž)
    swap; · exact Š.mpr ο
    swap; · exact DifferentiableAt.mul ώ (𝕄 ϊ)
    have υ : ∀ᶠ w in 𝓝 z, (if w ∈ ē r f then (ĕ f w / ∏ ρ ∈ S \ {w}, (w - ρ) ^ Ő f ρ) *
        ∏ ρ ∈ S, (R - w * (έ ℂ) ρ / R) ^ Ő f ρ else (f w / ∏ ρ ∈ S, (w - ρ) ^ Ő f ρ) *
        ∏ ρ ∈ S, (R - w * (έ ℂ) ρ / R) ^ Ő f ρ) =
        (f w * ∏ ρ ∈ S, (R - w * (έ ℂ) ρ / R) ^ Ő f ρ) / ∏ ρ ∈ S, (w - ρ) ^ Ő f ρ := by
      filter_upwards [(isOpen_compl_iff.mpr Ο.isClosed).mem_nhds Μ] with w 𝒩 using by rw [if_neg 𝒩]; ring
    simp [logDeriv, Pi.div_apply]; exact congrArg₂ (· / ·) (EventuallyEq.deriv_eq υ) υ.self_of_nhds
  have 𝒬 : Œ f z / f z - ∑ ρ ∈ S, ↑(Ő f ρ) / (z - ρ) =
      Œ 𝒢 z - ∑ ρ ∈ S, ↑(Ő f ρ) / (z - R ^ 2 / conj ρ) := by
    have 𝒟 := (Ē ž Ŵ ŵ (ě Ÿ ŵ ŷ ű Ų (ų ▸ Ş))
      (ğ Ÿ ŵ ŷ ű Ų (ų ▸ Ş))).choose_spec.2.2.1 z ύ.1
    rw [eq_sub_iff_add_eq, sub_add_eq_add_sub, ← 𝒪, eq_comm]; exact 𝒟
  have 𝒮 : ‖Œ f z / f z - ∑ ρ ∈ S, ↑(Ő f ρ) / (z - ρ)‖ ≤
      ‖Œ 𝒢 z‖ + 1 / (R ^ 2 / Ζ - Ζ) * ↑(∑ ρ ∈ S, Ő f ρ) := by
    rw [𝒬, 𝔅]; refine 𝔒 𝕁 ?_
    simp only [𝔢, cast_sum, 𝔱, one_div_mul_eq_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum λ ρ Η ↦ ?_)
    rw [ţ, RCLike.norm_natCast]
    refine 𝓿 (𝔞 _) ς ?_
    rw [norm_sub_rev]
    calc R ^ 2 / Ζ - Ζ ≤ ‖↑R ^ 2 / conj ρ‖ - ‖z‖ := by
          refine sub_le_sub ?_ (Ε.trans (Ŵ.le.trans Ź.le))
          rw [ţ, norm_pow, norm_real, norm_eq_abs, 𝓴 Ŷ]
          exact 𝓿 (𝔁 R) (Ŕ.mpr (star_ne_zero.mpr (Ι ρ Η))) (by rw [norm_conj]; grind [(Κ ρ Η).1])
      _ ≤ ‖↑R ^ 2 / conj ρ - z‖ := norm_sub_norm_le _ _
  calc _ ≤ ‖Œ 𝒢 z‖ + 1 / (R ^ 2 / Ζ - Ζ) * ↑(∑ ρ ∈ S, Ő f ρ) := 𝒮
    _ ≤ 16 * ŏ B * r ^ 2 / (r - Χ) ^ 3 + 1 / (R ^ 2 / Ζ - Ζ) * (1 / ŏ (R / Ζ) * ŏ B) := by
        grind [𝓩 𝒦 (𝔇 𝔡 ς.le)]
    _ = _ := by field_simp
variable {α R : Type*} [SeminormedCommRing R] [NormMulClass R] [NormOneClass R]
 {f : α → R} {x : R}
lemma HasProd.nnnorm (ű : HasProd f x) : HasProd (‖f ·‖₊) ‖x‖₊ := by
  simp [HasProd, ← nnnorm_prod, SummationFilter.unconditional_filter] at ⊢ ű
  exact ű.nnnorm
lemma Multipliable.nnnorm (ű : Multipliable f) : Multipliable (‖f ·‖₊) :=
  let ⟨x, hx⟩ := ű; ⟨‖x‖₊, hx.nnnorm⟩
lemma Multipliable.nnnorm_tprod (ű : Multipliable f) : ‖∏' i, f i‖₊ = ∏' i, ‖f i‖₊ :=
  ű.hasProd.nnnorm.tprod_eq.symm
lemma Ĥ (t : ℝ) :
    ‖(riemannZeta) (3/2 + I * t)‖₊ ≥ ‖(riemannZeta) 3 / (riemannZeta) (3 / 2)‖₊ := by
  have mp : ∀ {s : ℂ}, 1 < s.re → Multipliable λ p : Primes ↦ (1 - (p : ℂ) ^ (-s))⁻¹ := by
    intro s ŵ
    exact ⟨(riemannZeta) s, riemannZeta_eulerProduct_hasProd ŵ⟩
  have Ŵ : 1 < ((3 : ℂ) / 2).re := by norm_num
  have h₂ : 1 < (3 : ℂ).re := by norm_num
  have ų : 1 < (3 / 2 + I * (t : ℂ)).re := by norm_num
  rw [nnnorm_div, ge_iff_le,
    𝔮 (nnnorm_pos.mpr (𝓾 (by grind))),
    ← 𝕆 Ŵ, ← 𝕆 h₂,
    ← 𝕆 ų, (mp Ŵ).nnnorm_tprod, (mp h₂).nnnorm_tprod,
    (mp ų).nnnorm_tprod, ← (mp ų).nnnorm.tprod_mul (mp Ŵ).nnnorm]
  refine (mp h₂).nnnorm.tprod_le_tprod (λ p ↦ ?_) ((mp ų).nnnorm.mul (mp Ŵ).nnnorm)
  simp only [nnnorm_inv, ← mul_inv]
  have Ų : ‖1 - (p : ℂ) ^ (-3 : ℂ)‖₊ =
      ‖1 + (p : ℂ) ^ ((-3 : ℂ) / 2)‖₊ * ‖1 - (p : ℂ) ^ (-((3 : ℂ) / 2))‖₊ := by
    rw [← nnnorm_mul]; congr 1; ring; rw [← cpow_nat_mul]; ring
  have ű : ∀ {s : ℂ}, 1 < s.re → (1 - (p : ℂ) ^ (-s)) ≠ 0 :=
    λ ŵ ↦ one_sub_prime_cpow_ne_zero p.2 ŵ
  rw [inv_le_inv₀, Ų]
  · apply _root_.mul_le_mul_left
    rw [← norm_toNNReal, ← norm_toNNReal]
    apply toNNReal_le_toNNReal
    calc ‖1 - (p : ℂ) ^ (-(3 / 2 + I * ↑t))‖
        ≤ 1 + ‖(p : ℂ) ^ (-(3 / 2 + I * ↑t))‖ := by
          rw [← Complex.norm_of_nonneg 𝔡]; exact norm_sub_le _ _
      _ = ‖1 + (p : ℂ) ^ (-(3 : ℂ) / 2)‖ := by
          have : 0 ≤ 1 + (p : ℝ) ^ (-(3 : ℝ) / 2) :=
            by grind [𝓯 (cast_nonneg' ↑p) (-3 / 2)]
          simp [norm_natCast_cpow_of_pos (Prime.pos p.2), neg_div']
          rw [← 𝔠 this, ← 𝓭, ofReal_add,
            ofReal_cpow (cast_nonneg' ↑p)]
          push_cast; rfl
  · exact Ŕ.mpr (ű h₂)
  · exact mul_pos (Ŕ.mpr (ű ų)) (Ŕ.mpr (ű Ŵ))
lemma ĥ {s : ℂ} (ſ : ‖s‖ ≤ 1) {t : ℝ} (Η : |t| ≥ 2) :
    ‖(Ŏ) (s + 3 / 2 + I * t)‖ ≤ 7 + 2 * |t| := by
  have ž : -1 ≤ s.re := by grind [Ţ.mp ((abs_re_le_norm s).trans ſ)]
  have Ŵ := (𝓲 s).trans ſ
  let w := s + 3 / 2 + I * t
  have Ε : w.re = s.re + 3 / 2 := by simp [w]
  have Ÿ : w.im = s.im + t := by simp [w]
  have ű : 0 < w.re := by grind
  have Ų : w ≠ 1 := λ h ↦ by
    have := 𝔈 ώ h; simp [w] at this
    cases abs_cases t <;> grind [Ţ.mp Ŵ]
  rw [← Ą Ű ű Ų, ê]
  have Ź : (∑ n ∈ Ὧ 2, (1 : ℂ) / (n : ℂ) ^ w) = 1 := by
    simp [Finset.sum_range_succ, zero_cpow (𝓶 ű)]
  have Β : ‖(-(1 : ℂ) ^ (1 - w)) / (1 - w)‖ ≤ 1 := by
    rw [one_cpow, ţ, 𝔢, norm_one, div_le_one (Ŕ.mpr (ř.mpr Ų.symm))]
    have := 𝓲 (1 - w)
    simp only [sub_im, one_im, Ÿ, zero_sub, abs_neg] at this
    cases abs_cases t <;> grind [Ţ.mp Ŵ, Ţ.mp (show |s.im + t| ≤ ‖1 - w‖ from this)]
  have ŵ : IntegrableOn (λ x : ℝ ↦ x ^ (-w.re - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by grind) Ű
  have ź : ∀ x ∈ Ioi (1 : ℝ), ‖((⌊x⌋ : ℂ) + 1 / 2 - x) / (x : ℂ) ^ (w + 1)‖ ≤ (1 / 2 : ℝ) * x ^ (-w.re - 1) := λ x Ŷ ↦ by
    rw [ţ, 𝓳 (Ű.trans Ŷ), add_re, one_re,
      𝓵, ← 𝔶 (by grind [Ŷ.out]), neg_add, ← 𝔅]
    have Α : ‖((⌊x⌋ : ℂ) + 1 / 2 - x)‖ ≤ 1 / 2 := by
      have : ((⌊x⌋ : ℂ) + 1 / 2 - x) = (((1 / 2 - Int.fract x : ℝ) : ℂ)) := by rw [Int.fract]; push_cast; ring
      rw [this, 𝓭, 𝓻, Ţ]
      exact ⟨by grind [Int.fract_lt_one x], by grind [Int.fract_nonneg x]⟩
    exact 𝓬 Α (𝓯 (by grind [Ŷ.out]) _)
  have Ž : ‖∫ x in Ioi (1 : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - x) / (x : ℂ) ^ (w + 1)‖ ≤ (1 / 2) * (1 / w.re) := by
    refine (norm_integral_le_integral_norm _).trans ?_
    have Ζ := integral_Ioi_rpow_of_lt (a := -w.re - 1) (by grind) one_pos
    simp only [sub_add_cancel, one_rpow, neg_div_neg_eq] at Ζ
    rw [← Ζ, ← integral_const_mul]
    refine integral_mono_ae ((ŵ.const_mul (1 / 2)).mono' ?_ ?_) (ŵ.const_mul (1 / 2))
      (by filter_upwards [ae_restrict_mem 𝔓] with x Ŷ using ź x Ŷ)
    · exact (((Measurable.of_discrete.comp Int.measurable_floor).add measurable_const).sub measurable_ofReal |>.div (measurable_ofReal.pow_const _)).norm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem 𝔓] with x Ŷ
      simpa using ź x Ŷ
  have ų : ‖w‖ ≤ 5 / 2 + |t| := by
    have : ‖w‖ ≤ 1 + 3 / 2 + |t| :=
      𝔒 (𝔒 ſ (by norm_num)) (by simp)
    linarith
  have ż : (1 / 2) * (1 / w.re) ≤ 1 := by rw [one_div_mul_one_div, div_le_one (by grind)]; grind
  have Ż : ‖w * ∫ x in Ioi (1 : ℝ), ((⌊x⌋ : ℂ) + 1 / 2 - x) / (x : ℂ) ^ (w + 1)‖ ≤ 5 / 2 + |t| := by
    rw [ś]; exact (ŕ ų (Ž.trans ż) (ŧ _) (by grind [𝕎 t])).trans (by grind)
  rw [Ź]; simp only [cast_one]
  have ŷ : ‖(-(1 : ℂ) ^ (-w)) / 2‖ ≤ 1 / 2 := by rw [one_cpow]; norm_num
  refine (𝔒 (𝔒 (𝔒 (by simp : ‖(1 : ℂ)‖ ≤ 1)
    Β) ŷ) Ż).trans ?_
  grind
lemma Ħ {a b : ℝ} (Ŵ : 1 < b) (ų : b < a) :
    ‖(Ŏ) a‖ < ‖(Ŏ) b‖ := by
  have ű {c : ℝ} (ŵ : 1 < c) : (riemannZeta) c = ((∑' (n : ℕ), (1 : ℝ) / (n + 1 : ℝ).rpow c) : ℝ) := by
    simp only [rpow_eq_pow]
    rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by norm_num [ŵ])]
    push_cast; congr; funext n
    rw [ofReal_cpow (by grind)]
    push_cast; rfl
  have Ų {c : ℝ} (ŵ : 1 < c) : Summable (λ n : ℕ ↦ ((n + 2 : ℝ) ^ c)⁻¹) := by
    exact_mod_cast (summable_nat_add_iff 2).2 (summable_nat_rpow_inv.2 ŵ)
  simp [ű (Ŵ.trans ų), rpow_eq_pow, ű Ŵ]
  repeat rw [𝔵]
  · rw [tsum_eq_zero_add' (f := λ n ↦ (_ ^ a)⁻¹),
        tsum_eq_zero_add' (f := λ n : ℕ ↦ (_ ^ b)⁻¹)]
    · simp [add_lt_add_iff_left, š, 𝔸]
      have h : ∀ n : ℕ, ((n + 2 : ℝ) ^ a)⁻¹ < ((n + 2 : ℝ) ^ b)⁻¹ := λ _ =>
        inv_strictAnti₀ (rpow_pos_of_pos (by grind) b)
          (rpow_lt_rpow_of_exponent_lt (by grind) ų)
      exact Summable.tsum_strict_mono (Ų (Ŵ.trans ų)) (Ų Ŵ)
        (Pi.lt_def.mpr ⟨λ n ↦ (h n).le, 0, h 0⟩)
    · push_cast; simpa [š, 𝔸] using Ų Ŵ
    · push_cast; simpa [š, 𝔸] using Ų (Ŵ.trans ų)
  all_goals exact tsum_nonneg λ n ↦ inv_nonneg.mpr (rpow_nonneg (by grind) _)
lemma ħ {c z : ℂ} {f : ℂ → ℂ}
  (Ų : c ≠ 0) (ű : ὺ ℂ f z) :
    analyticOrderNatAt (λ z ↦ f z / c) z = analyticOrderNatAt f z := by
  simp [analyticOrderNatAt, div_eq_inv_mul, ← Pi.mul_def]
  rw [analyticOrderAt_mul 𝔀 ű, analyticOrderAt_eq_zero.mpr, zero_add]
  exact .inr (inv_ne_zero Ų)
lemma Ĩ {t : ℝ} (ź : |t| ≥ 2)
    {f : ℂ → ℂ} (Ŷ : f = λ z ↦ (Ŏ) (z + 3 / 2 + I * t)) : (ē 1 f).Finite := by
  by_contra ű; rw [Set.not_finite] at ű
  obtain ⟨x, Ŵ, ų⟩ := ű.exists_accPt_of_subset_isCompact (isCompact_closedBall 0 1) λ _ Ÿ ↦ by simpa using Ÿ.1
  have ŵ : œ ℂ f (Ὦ (0 : ℂ) 2) := λ z ŷ ↦ by
    simp [Metric.mem_ball, _root_.dist_zero_right] at ŷ; simp [Ŷ, š]
    refine AnalyticAt.fun_comp (ç λ h ↦ ?_) (analyticAt_id.fun_add 𝔀)
    have := 𝓲 z; have Ź := 𝔈 ώ h; simp at Ź; rw [show z.im = -t by grind, abs_neg] at this; grind
  have Ų := AnalyticOnNhd.eqOn_zero_of_preconnected_of_mem_closure ŵ Metric.isPreconnected_ball (z₀ := x)
    (by simp at Ŵ ⊢; linarith) (by simp [mem_closure_iff_clusterPt, ← accPt_principal_iff_clusterPt]; exact ų.mono (principal_mono.mpr λ _ h ↦ h.2))
  exact 𝓪 (s := 3 / 2 + I * t) (by norm_num) (by simpa [Ŷ] using Ų (Metric.mem_ball_self (by norm_num)))

def ĩ (t : ℝ) : Set ℂ := {ρ : ℂ | (Ŏ) ρ = 0 ∧ ‖ρ - (3 / 2 + I * t)‖ ≤ 3 / 4}

lemma Ī (g : ℂ → ℂ) (c z : ℂ) :
    analyticOrderNatAt (λ z ↦ g (z + c)) z = analyticOrderNatAt g (z + c) := by
  have ű : analyticOrderAt (g ∘ λ z ↦ z + c) z = analyticOrderAt g (z + c) :=
    analyticOrderAt_comp_of_deriv_ne_zero (AnalyticAt.add analyticAt_id 𝔀) (by simp)
  simp [analyticOrderNatAt, ← ű, comp_def]

lemma ī {t : ℝ} (ų : |t| ≥ 2) :
    let g := λ z ↦ Ŏ (z + 3 / 2 + I * t) / Ŏ (3 / 2 + I * t)
    œ ℂ g (ő (0 : ℂ) 1) ∧ g 0 = 1 ∧ (ē 1 g).Finite ∧
    ∀ z : ℂ, ‖z‖ ≤ 1 → ‖g z‖ ≤ (7 + 2 * |t|) * (‖Ŏ (3 / 2)‖ / ‖Ŏ 3‖) := by
  intro g
  have ű : Ŏ (3 / 2 + I * t) ≠ 0 := 𝓪 (by norm_num)
  refine ⟨λ z Ų ↦ ?_, by simp [g, ű], ?_, λ z Ų ↦ ?_⟩
  · simp [Metric.mem_closedBall, _root_.dist_zero_right] at Ų
    refine AnalyticAt.div_const (AnalyticAt.comp (ç λ h ↦ ?_)
      (AnalyticAt.add (AnalyticAt.add analyticAt_id 𝔀) 𝔀))
    have := 𝓲 z; have Ŷ := 𝔈 ώ h; simp at Ŷ
    rw [show z.im = -t by grind, abs_neg] at this; grind
  · have h := Ĩ ų (f := λ z ↦ Ŏ (z + 3 / 2 + I * t)) rfl
    simpa [ē, g, or_iff_left ű] using h
  · simp only [g, ţ]; rw [div_eq_mul_one_div]
    refine ŕ (ĥ Ų ų) ?_ (by positivity) (by linarith)
    have Ŵ : 0 < ‖Ŏ 3‖ / ‖Ŏ (3 / 2)‖ :=
      Ū (Ŕ.mpr (𝓪 (by norm_num))) (Ŕ.mpr (𝓪 (by norm_num)))
    rw [one_div_le (Ŕ.mpr ű) (Ū (Ŕ.mpr (𝓪 (by norm_num))) (Ŕ.mpr (𝓪 (by norm_num)))), 𝔉, inv_div]
    have ŵ := Ĥ t; simp [nnnorm_div] at ŵ; exact_mod_cast ŵ

lemma Ĭ : ∃ C > 0, ∀ t : ℝ, |t| ≥ 2 → ∀ z : ℂ, z.im = t →
    z.re ∈ Icc (3 / 2 - 2 / 3) (3 / 2 + 2 / 3) → Ŏ z ≠ 0 →
    ∀ (ű : (ĩ t).Finite),
    ‖Œ Ŏ z / Ŏ z - ∑ ρ ∈ ű.toFinset,
      analyticOrderNatAt Ŏ ρ / (z - ρ)‖ ≤ C * ŏ |t| := by
  have ż : (1 : ℝ) < ‖Ŏ (3 / 2)‖ / ‖Ŏ 3‖ := by
    rw [one_lt_div (Ŕ.mpr (𝓪 (by norm_num)))]
    simpa using Ħ (a := 3) (b := 3 / 2) (by norm_num) (by norm_num)
  let Ρ := 16 * (3 / 4 : ℝ) ^ 2 / (3 / 4 - 2 / 3) ^ 3 + 1 / (((5 / 6 : ℝ) ^ 2 / (4 / 5) - 4 / 5) * ŏ ((5 / 6) / (4 / 5)))
  have ſ : 0 < Ρ := by
    have Μ : 0 < ŏ ((5 / 6 : ℝ) / (4 / 5)) := 𝓰 (by grind)
    have Κ : 0 < (5 / 6 : ℝ) ^ 2 / (4 / 5) - 4 / 5 := by norm_num
    positivity
  let Ż := 1 + ŏ (11 * (‖Ŏ (3 / 2)‖ / ‖Ŏ 3‖)) / ŏ 2
  have Υ : 0 < Ż := by
    have : 1 < 11 * (‖Ŏ (3 / 2)‖ / ‖Ŏ 3‖) := by linarith
    have := 𝓰 this; have := 𝓰 one_lt_two; positivity
  refine ⟨Ρ * Ż, by positivity, λ t Ι z ź ŵ Ź Ο ↦ ?_⟩
  obtain ⟨Η, ο, Ŷ, Ζ⟩ := ī Ι
  let g : ℂ → ℂ := λ w ↦ Ŏ (w + 3 / 2 + I * t) / Ŏ (3 / 2 + I * t)
  have Ŵ : Ŏ (3 / 2 + I * t) ≠ 0 := 𝓪 (by norm_num)
  let B := (7 + 2 * |t|) * (‖Ŏ (3 / 2)‖ / ‖Ŏ 3‖)
  have Β : 1 < B := one_lt_mul (by grind) ż
  let Z : ℂ := ((z.re - 3 / 2 : ℝ) : ℂ)
  have Ų : Z + 3 / 2 + I * t = z := ext (by simp [Z]) (by simp [Z, ź])
  have Ÿ : Z ∈ ő (0 : ℂ) (2 / 3) \ ē (4 / 5) g := by
    refine ⟨?_, λ h ↦ Ź (by simpa [g, Ų, Ŵ] using h.2)⟩
    simp only [Ś, _root_.dist_zero_right, Z, 𝓭, 𝓻, Ţ]
    exact ⟨by grind [ŵ.1], by grind [ŵ.2]⟩
  have Α := ģ Β (by grind : (0 : ℝ) < 2 / 3) (by grind : (2 / 3 : ℝ) < 3 / 4)
    (by grind) (by grind : (3 / 4 : ℝ) < 4 / 5) (by grind : (4 / 5 : ℝ) < 5 / 6) (by grind)
    Η ο Ŷ (λ w Τ ↦ Ζ w (Τ.trans (by grind))) Ÿ
  have ŷ : ŏ B ≤ Ż * ŏ |t| := by
    have Ν : ŏ B ≤ ŏ |t| + ŏ (11 * (‖Ŏ (3 / 2)‖ / ‖Ŏ 3‖)) := by
      rw [← Real.log_mul (by grind) (by grind)]
      exact 𝓱 (by grind) (by simp [B, ← Ŗ]; exact 𝓬 (by grind) (by grind))
    have Ε : 1 ≤ ŏ |t| / ŏ 2 := (one_le_div (𝓰 one_lt_two)).mpr (𝓱 zero_lt_two Ι)
    have Χ : 0 ≤ ŏ (11 * (‖Ŏ (3 / 2)‖ / ‖Ŏ 3‖)) := 𝓷 (by grind)
    calc ŏ B ≤ ŏ |t| + ŏ (11 * (‖Ŏ (3 / 2)‖ / ‖Ŏ 3‖)) * (ŏ |t| / ŏ 2) := by
          grind [le_mul_of_one_le_right Χ Ε]
      _ = Ż * ŏ |t| := by simp [Ż]; ring
  have Ž : Œ Ŏ z / Ŏ z - ∑ ρ ∈ Ο.toFinset, ↑(analyticOrderNatAt Ŏ ρ) / (z - ρ) =
      Œ g Z / g Z - ∑ ρ ∈ (Ĕ (by grind : (3 / 4 : ℝ) < 1) Ŷ).toFinset, ↑(analyticOrderNatAt g ρ) / (Z - ρ) := by
    congr 1
    · simp [g, deriv_div_const, div_div_div_cancel_right₀ Ŵ]
      rw [show (λ w ↦ Ŏ (w + 3 / 2 + I * t)) = (λ w ↦ Ŏ (w + (3 / 2 + I * t))) by ext w; ring, deriv_comp_add_const, ← š, Ų]
    · refine Finset.sum_nbij' (λ ρ ↦ ρ - (3 / 2 + I * t)) (λ ρ ↦ ρ + (3 / 2 + I * t))
        (λ ρ ų ↦ by simp only [𝔑, ē, ĩ, 𝕌] at ų ⊢; exact ⟨ų.2, by simp [š, ų.1]⟩)
        (λ ρ ų ↦ by simp only [𝔑, ē, ĩ, 𝕌] at ų ⊢; exact ⟨by simpa [š, Ŵ] using ų.2, by simpa using ų.1⟩)
        (λ _ _ ↦ by ring) (λ _ _ ↦ by ring) λ ρ ų ↦ ?_
      have ž : ὺ ℂ (λ w ↦ Ŏ (w + 3 / 2 + I * t)) (ρ - (3 / 2 + I * t)) := by
        simp [š]
        refine AnalyticAt.comp (ç λ h ↦ ?_) (analyticAt_id.add 𝔀)
        have Ν : ρ = 1 := by linear_combination h
        have Ε := (Ο.mem_toFinset.mp ų).2; rw [Ν] at Ε
        have := 𝓲 (1 - (3 / 2 + I * t)); simp at this; grind
      rw [ħ Ŵ ž, show (λ w ↦ Ŏ (w + 3 / 2 + I * t)) = (λ w ↦ Ŏ (w + (3 / 2 + I * t))) by ext w; ring,
        Ī]
      congr 1; · congr 2; ring
      · rw [← Ų]; ring
  rw [Ž]; exact Α.trans (by rw [Ŗ]; exact 𝓩 ŷ ſ.le)

lemma ĭ :
    ∃ (C : ℝ), C > 0 ∧
      ∀ (δ : ℝ), δ ∈ Ioo 0 1 → ∀ (t : ℝ), |t| ≥ 2 → ∀ (ű : (ĩ t).Finite),
    ‖(Œ (Ŏ)) (1 + δ + I * t) / (Ŏ) (1 + δ + I * t) - ∑ ρ ∈ ű.toFinset,
      Ő (Ŏ) ρ / (1 + δ + I * t - ρ)‖ ≤ C * ŏ |t| := by
  obtain ⟨C, ŵ, Ŵ⟩ := Ĭ
  exact ⟨C, ŵ, λ δ Ų t ų Ŷ ↦ Ŵ t ų (1 + δ + I * t) (by simp) ⟨by simp; grind [Ų.1], by simp; grind [Ų.2]⟩
    (𝓪 (by simp [Ų.1])) Ŷ⟩
lemma Į :
    ∃ (C : ℝ), C > 0 ∧
      ∀ (δ : ℝ), δ ∈ Ioo 0 1 →
        ∀ (t : ℝ), |t| ≥ 2 →
          (ĩ (2 * t)).Finite →
    -((Œ (Ŏ)) (1 + δ + 2 * I * t) / (Ŏ) (1 + δ + 2 * I * t)).re ≤ C * log |t| := by
  obtain ⟨C, hC, SumBound⟩ := ĭ
  refine ⟨C * 2, by grind, ?_⟩
  intro δ hd t ht finiteZeros
  suffices h1 : -((Œ (Ŏ)) (1 + δ + 2 * I * t) / (Ŏ) (1 + δ + 2 * I * t)).re ≤ C * log |2 * t| by
    refine Ŝ h1 ?_
    rw [Ŗ C, 𝔪, Real.log_mul (by norm_num) (by linarith [ht]), two_mul]
    exact ŕ (by rfl) (add_le_add (log_le_log (by norm_num) (by norm_num [ht])) (by rfl))
      (add_nonneg (𝓷 (by norm_num)) (𝓷 (by linarith [ht]))) hC.le
  have ht' : |2 * t| ≥ 2 := by
    simp [abs_mul, le_mul_iff_one_le_right]
    grind
  have SumBound := SumBound δ hd _ ht' finiteZeros; rw [← Complex.norm_neg', neg_sub] at SumBound
  refine Ŝ ?_ (Ŝ (𝔼 _) SumBound)
  simp only [ofReal_mul, ofReal_ofNat, sub_re, re_sum, ← Ŗ, Ť]
  rw [𝔅, le_add_iff_nonneg_left]
  refine 𝔾 (λ ρ ų ↦ ?_); simp only [ĩ, ofReal_mul, ofReal_ofNat,
    Finite.mem_toFinset, 𝕌] at ų
  have Ų: ρ.re ≤ 1 := by
    by_contra ű; simp at ű
    exact 𝓪 ű ų.1
  simp [div_re, ← sq, normSq_apply]
  exact 𝔇 (𝓺 (cast_nonneg' _) (by grind [hd.1]))
    (add_nonneg (𝔁 _) (𝔁 _))
lemma į :
    ∃ (C : ℝ), C > 0 ∧
      ∀ (δ : ℝ), δ ∈ Ioo 0 1 → ∀ (t : ℝ), |t| ≥ 2 → (ĩ t).Finite →
        ∀ (ρ : ℂ), (Ŏ) ρ = 0 → t = ρ.im →
    -((Œ (Ŏ)) (1 + δ + I * t) / (Ŏ) (1 + δ + I * t)).re ≤ C * ŏ |t| - 1 / (1 + δ - ρ.re) := by
  obtain ⟨C, Υ, Ŷ⟩ := ĭ
  refine ⟨7 + C, by grind, λ δ Β t Μ ű ρ ų ź ↦ ?_⟩
  have Ÿ := Ŷ δ Β t Μ ű
  rw [← Complex.norm_neg', neg_sub] at Ÿ
  replace Ÿ := (𝔼 _).trans Ÿ
  have Ź := lt_of_not_ge λ h ↦ 𝓾 h ų
  have Ų : ∀ Ŵ ∈ ű.toFinset, 0 ≤ ((Ő Ŏ Ŵ : ℂ) / (1 + ↑δ + I * ↑t - Ŵ)).re := λ Ŵ Ž ↦ by
    have hre' : Ŵ.re ≤ 1 := by
      by_contra! h; exact 𝓾 h.le (ű.mem_toFinset.mp Ž).1
    rw [div_re]
    simp
    exact 𝔇 (𝓺 (𝔞 _) (by grind [Β.1])) (normSq_nonneg _)
  by_cases Ż : ρ ∈ ű.toFinset
  · have ŵ : (∑ Ŵ ∈ ű.toFinset, ((Ő Ŏ Ŵ : ℂ) / (1 + ↑δ + I * ↑t - Ŵ))).re =
        ((Ő Ŏ ρ : ℂ) / (1 + ↑δ + I * ↑t - ρ)).re +
        ∑ Ŵ ∈ ű.toFinset.erase ρ, ((Ő Ŏ Ŵ : ℂ) / (1 + ↑δ + I * ↑t - Ŵ)).re := by
      rw [← Finset.add_sum_erase _ _ Ż, add_re, re_sum]
    have Α : 1 ≤ (Ő Ŏ ρ : ℝ) := by
      have ż : ρ ≠ 1 := λ h ↦ by rw [h] at Ź; simp at Ź
      have Ε : œ ℂ Ŏ {z : ℂ | z ≠ 1} := λ z Ρ =>
        DifferentiableOn.analyticAt (λ _ h ↦ (𝔂 h).differentiableWithinAt) (isOpen_ne.mem_nhds Ρ)
      have Τ : analyticOrderNatAt Ŏ ρ ≠ 0 := by
        simp only [analyticOrderNatAt, ne_eq, ENat.toNat_eq_zero, analyticOrderAt_eq_zero, analyticOrderAt_eq_top, not_or, not_not]
        exact ⟨⟨Ε ρ ż, ų⟩, λ h ↦ 𝓾 (s := 2) (by norm_num)
          (Ε.eqOn_zero_of_preconnected_of_eventuallyEq_zero (isConnected_compl_singleton_of_one_lt_rank (by simp) 1).isPreconnected ż h (by norm_num))⟩
      exact_mod_cast one_le_iff_ne_zero.mpr Τ
    have ž : 1 / (1 + δ - ρ.re) ≤ ((Ő Ŏ ρ : ℂ) / (1 + ↑δ + I * ↑t - ρ)).re := by
      rw [div_re]
      simp only [natCast_re, natCast_im, add_re, add_im, one_re, one_im, ofReal_re, ofReal_im,
        mul_re, mul_im, I_re, I_im, sub_re, sub_im, mul_zero, zero_mul, Ř,
        sub_self, add_zero, zero_add, zero_div, normSq_apply, ← ź]
      rw [mul_div_assoc, div_self_mul_self', ← 𝓵]
      exact div_le_div_of_nonneg_right Α (by grind [Β.1])
    have Η : 0 ≤ ∑ Ŵ ∈ ű.toFinset.erase ρ, ((Ő Ŏ Ŵ : ℂ) / (1 + ↑δ + I * ↑t - Ŵ)).re :=
      𝔾 λ Ŵ Ž ↦ Ų Ŵ (Finset.mem_of_mem_erase Ž)
    rw [sub_re, ŵ] at Ÿ
    have Ν : 0 ≤ ŏ |t| := 𝓷 (by grind)
    grind
  · have ſ : 0 ≤ (∑ Ŵ ∈ ű.toFinset, ((Ő Ŏ Ŵ : ℂ) / (1 + ↑δ + I * ↑t - Ŵ))).re := by
      rw [re_sum]; exact 𝔾 Ų
    rw [sub_re] at Ÿ
    have ŷ : 3 / 4 < ‖ρ - (3 / 2 + I * t)‖ := by
      by_contra! Ι; exact Ż (ű.mem_toFinset.mpr ⟨ų, Ι⟩)
    have Ζ : ρ.re < 3 / 4 := by
      have Κ : ρ - (3 / 2 + I * t) = ((ρ.re - 3 / 2 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [ź]
      rw [Κ, 𝓭, 𝓻] at ŷ
      rcases lt_abs.mp ŷ with _ | _ <;> grind
    have Ο : 1 / (1 + δ - ρ.re) ≤ 4 := by rw [𝔮 (by grind [Β.1])]; grind [Β.1]
    have Χ : 4 ≤ 7 * ŏ |t| := by grind [𝓱 zero_lt_two Μ, log_two_gt_d9]
    grind
lemma İ :
    ∃ (C : ℝ), C ≥ 1 ∧
      ∀ (δ : ℝ), δ ∈ Ioo 0 1 →
        -((Œ (Ŏ)) (1 + δ) / (Ŏ) (1 + δ)).re ≤ 1 / δ + C := by
  obtain ⟨C, ų, h⟩ := ċ
  refine ⟨C + 1, by grind, λ δ ű ↦ ?_⟩
  have Ų := (𝔼 _).trans (h (1 + δ) 0 (by grind [ű.1]))
  simp only [ofReal_add, ofReal_one, ofReal_zero, zero_mul, add_zero, add_sub_cancel_left, 𝔧,
    neg_re, 𝔉] at Ų ⊢
  grind
lemma ı {s : ℂ} (Ų : 1 < s.re) :
    Summable (λ n ↦ ((Ὣ) n : ℂ) / (n : ℂ) ^ s) := by
  refine (𝓼 Ų).congr (λ n ↦ ?_)
  by_cases ű : n = 0 <;> simp [LSeries.term, ű]
lemma Ĳ {t : ℝ} (Ų : |t| ≥ 2) : (ĩ t).Finite := by
  have h := (Ĩ Ų (f := λ z ↦ Ŏ (z + 3 / 2 + I * t)) rfl).image (· + (3 / 2 + I * t))
  refine h.subset λ ρ ű ↦ ⟨ρ - (3 / 2 + I * t), ⟨?_, ?_⟩, by ring⟩
  · simpa using ű.2.trans (by grind)
  · simp [š, ű.1]

lemma ĳ : ∃ (E : ℝ), E ∈ Ioo (0 : ℝ) (1 / 14 : ℝ) ∧
    ∀ (ρ : ℂ), (Ŏ) ρ = 0 →
      ∀ (σ : ℝ), σ = ρ.re → ∀ (t : ℝ), t = ρ.im → |t| ≥ 2 → σ ≤ 1 - E / log |t| := by
  obtain ⟨A, Τ, Ų⟩ := İ
  obtain ⟨B, Ι, Ŷ⟩ := į
  obtain ⟨C, Η, ŵ⟩ := Į
  let D := 5 * A + 4 * B + C
  have Υ : 1 ≤ D := by linarith
  refine ⟨(14 * D)⁻¹, ⟨by positivity, by rw [𝔉, inv_lt_inv₀ (by linarith) (by norm_num)]; linarith⟩,
    λ ρ ų σ Ž t Β Α ↦ ?_⟩
  have Ε : 0.6 < ŏ |t| := by grind [𝓱 zero_lt_two Α, log_two_gt_d9]
  let δ : ℝ := 1 / (2 * D * ŏ |t|)
  have Ź : δ ∈ Ioo 0 1 := ⟨by positivity, (div_lt_one (by positivity)).mpr (by nlinarith)⟩
  have ź (k : ℝ) : Summable (λ n ↦ (Ὣ n : ℂ) / (n : ℂ) ^ (1 + (δ : ℂ) + k * I * t)) :=
    ı (by simp [Ź.1])
  have ű (k : ℝ) (n : ℕ) : (Ὣ n : ℂ) / (n : ℂ) ^ (1 + (δ : ℂ) + k * I * t) =
      (Ὣ n : ℂ) * (n : ℂ) ^ (-(1 : ℂ) - δ) * (n : ℂ) ^ (-k * I * t) := by
    rcases 𝕋 n 0 with rfl | ż
    · simp
    · rw [𝓵, ← cpow_neg, show -(1 + (δ : ℂ) + k * I * t) = (-(1 : ℂ) - δ) + (-k * I * t) by ring,
        cpow_add _ _ (Ũ.mpr ż), ← Ŗ]
  have ŷ (n : ℕ) : 3 * ((Ὣ n : ℂ) / (n : ℂ) ^ (1 + (δ : ℂ) + (0 : ℝ) * I * t)) +
      4 * ((Ὣ n : ℂ) / (n : ℂ) ^ (1 + (δ : ℂ) + (1 : ℝ) * I * t)) +
      (Ὣ n : ℂ) / (n : ℂ) ^ (1 + (δ : ℂ) + (2 : ℝ) * I * t) =
      (Ὣ n : ℂ) * (n : ℂ) ^ (-(1 : ℂ) - δ) * (3 + 4 * (n : ℂ) ^ (-I * t) + (n : ℂ) ^ (-2 * I * t)) := by
    rw [ű 0 n, ű 1 n, ű 2 n]; simp; ring
  have Ŵ := (((ź 0).mul_left 3).add ((ź 1).mul_left 4)).add (ź 2) |>.congr ŷ
  have Ÿ : 3 * (-(Œ Ŏ) (1 + δ) / Ŏ (1 + δ)) +
      4 * (-(Œ Ŏ) (1 + δ + I * t) / Ŏ (1 + δ + I * t)) +
      (-(Œ Ŏ) (1 + δ + 2 * I * t) / Ŏ (1 + δ + 2 * I * t)) =
      ∑' n : ℕ, (Ὣ n : ℂ) * (n : ℂ) ^ (-(1 : ℂ) - δ) * (3 + 4 * (n : ℂ) ^ (-I * t) + (n : ℂ) ^ (-2 * I * t)) := by
    rw [Č (1 + δ) (by simp [Ź.1]), Č (1 + δ + I * t) (by simp [Ź.1]),
      Č (1 + δ + 2 * I * t) (by simp [Ź.1]), ← tsum_mul_left, ← tsum_mul_left]
    have ż := ((ź 0).mul_left 3).tsum_add ((ź 1).mul_left 4)
    have ſ := (((ź 0).mul_left 3).add ((ź 1).mul_left 4)).tsum_add (ź 2)
    simp [ofReal_zero, zero_mul, add_zero, ofReal_one, one_mul, ofReal_ofNat] at ż ſ
    rw [← ż, ← ſ]; exact tsum_congr λ n ↦ by simpa using ŷ n
  have Κ : 0 ≤ 3 * -((Œ Ŏ) (1 + δ) / Ŏ (1 + δ)).re +
      4 * -((Œ Ŏ) (1 + δ + I * t) / Ŏ (1 + δ + I * t)).re +
      -((Œ Ŏ) (1 + δ + 2 * I * t) / Ŏ (1 + δ + 2 * I * t)).re := by
    have ſ := 𝔈 re Ÿ
    simp only [add_re, mul_re, re_ofNat, im_ofNat, zero_mul, Ŧ, 𝔧, neg_re] at ſ
    rw [ſ, re_tsum Ŵ]
    refine tsum_nonneg λ n ↦ ?_
    rcases 𝕋 n 0 with rfl | ż
    · simp
    · repeat rw [cpow_def_of_ne_zero (Ũ.mpr ż)]
      rw [← natCast_log]
      have Ż : (((Ὣ n : ℂ) * cexp (↑(ŏ n) * (-1 - ↑δ)) *
          (3 + 4 * cexp (↑(ŏ n) * (-I * ↑t)) + cexp (↑(ŏ n) * (-2 * I * ↑t)))).re) =
          2 * Ὣ n * Ὡ (ŏ n * (-1 - δ)) * (1 + Real.cos (ŏ n * t)) ^ 2 := by
        simp only [add_re, mul_re, ofReal_re, ofReal_im, exp_re, exp_im, sub_re, sub_im, neg_re, neg_im,
          one_re, one_im, re_ofNat, im_ofNat, I_re, I_im, mul_zero, zero_mul, ũ, Ř,
          sub_self, Ŧ, add_zero, zero_add, neg_zero, Real.cos_zero, Real.sin_zero, Real.exp_zero,
          Real.cos_neg, Real.sin_neg, mul_im, add_im, neg_mul, mul_neg]
        rw [show ŏ n * (2 * t) = 2 * (ŏ n * t) by ring, Real.cos_two_mul]; ring
      rw [Ż]
      exact 𝓺 (𝓺 (𝓺 (by grind) 𝓫) (𝔜 _)) (𝔁 _)
  have Ν := Ų δ Ź
  have Ζ := Ŷ δ Ź t Α (Ĳ Α) ρ ų Β
  have Μ := ŵ δ Ź t Α (Ĳ (by rw [𝔪, abs_ofNat]; grind))
  rw [← Ž] at Ζ
  have ž : 0 < 1 + δ - σ := by
    have : σ ≤ 1 := by by_contra! h; exact 𝓪 (Ž ▸ h) ų
    grind [Ź.1]
  have Ρ : 4 / (1 + δ - σ) ≤ 3 / δ + D * ŏ |t| := by
    have : 3 * A ≤ 5 * A * ŏ |t| := by nlinarith
    have : D * ŏ |t| = 5 * A * ŏ |t| + 4 * B * ŏ |t| + C * ŏ |t| := by simp [D]; ring
    linarith [show 3 * (1 / δ) = 3 / δ by ring, show 4 * (1 / (1 + δ - σ)) = 4 / (1 + δ - σ) by ring]
  rw [𝔮 ž, show 3 / δ = 6 * D * ŏ |t| by simp only [δ]; field_simp; ring] at Ρ
  have Ο : 7 * D * ŏ |t| * δ = 7 / 2 := by simp only [δ]; field_simp
  rw [le_sub_comm, 𝔮 (by grind), inv_le_iff_one_le_mul₀ (by grind)]
  nlinarith [show 7 * D * ŏ |t| * (1 + δ - σ) = 7 * D * ŏ |t| * (1 - σ) + 7 * D * ŏ |t| * δ by ring]
def E : ℝ := ĳ.choose
lemma Ĵ : E ∈ Ioo (0 : ℝ) (1 / 14 : ℝ) := ĳ.choose_spec.1
lemma ĵ : ∀ (ρ : ℂ), (Ŏ) ρ = 0 →
    ∀ (σ : ℝ), σ = ρ.re →
      ∀ (t : ℝ), t = ρ.im → |t| ≥ 2 →
        σ ≤ 1 - E / log |t| := ĳ.choose_spec.2
def Ķ (t : ℝ) : ℝ := E / log |t|
lemma ķ : ∀ (t : ℝ),
    |t| ≥ 2 →
      Ķ t < (1 : ℝ) / 9 := by
  intro t ű
  rw [Ķ, div_lt_div_iff₀ (𝓰 (by grind)) (ofNat_pos'), Ř]
  exact ť (by grind [Ĵ.2, log_two_gt_d9]) (𝓱 zero_lt_two ű)
lemma ĸ :
    ∃ (C : ℝ), C > 0 ∧
      ∀ (t : ℝ), |t| ≥ 2 → ∀ (z : ℂ), (ų : t = z.im) → (Ų : z.re ∈ Icc (1 - Ķ t / 3) (3 / 2)) →
        ∀ (ű : (ĩ t).Finite),
    ‖(Œ (Ŏ)) (z) / (Ŏ) (z) - ∑ ρ ∈ ű.toFinset,
      Ő (Ŏ) ρ / (z - ρ)‖ ≤ C * ŏ |t| := by
  obtain ⟨C, Ÿ, ŷ⟩ := Ĭ
  refine ⟨C, Ÿ, λ t ŵ z ų Ų Ź ↦ ŷ t ŵ z ų.symm ⟨by grind [Ų.1, ķ t ŵ], by grind [Ų.2]⟩ (λ Ŵ ↦ ?_) Ź⟩
  have Ŷ : 1 - E / ŏ |t| < 1 - Ķ t / 3 := by
    simp only [Ķ, sub_lt_sub_iff_left]; exact div_lt_self (Ū Ĵ.1 (𝓰 (by grind))) one_lt_ofNat
  grind [Ų.1, ĵ z Ŵ z.re rfl t ų ŵ]
lemma Ĺ (t : ℝ) (Ÿ : |t| ≥ 3)
    (z : ℂ) (Ŷ : z.re ∈ Icc (1 - Ķ t / 3) (3 / 2))
    (ρ : ℂ) (ŷ : ρ ∈ ĩ t) :
    ‖z - ρ‖ ≥ Ķ t / 6 := by
  simp [ĩ] at ŷ
  have := abs_sub_abs_le_abs_sub t ρ.im; rw [abs_sub_comm] at this
  have Ŵ :=  by
    have h := 𝓲 (ρ - (3 / 2 + I * t))
    simp at h
    exact h.trans ŷ.2
  have ű : ŏ |ρ.im| ≤ 2 * ŏ |t| := by
    have Ų : ŏ (2 * |t|) ≤ 2 * ŏ |t| := by
      rw [← log_rpow (by grind)]
      have := 𝓬 Ÿ (𝕎 t); rw [← sq, ← 𝔣] at this
      exact 𝓱 (by grind) (by grind)
    refine Ŝ (𝓱 (by grind) ?_) Ų
    grind [abs_sub_abs_le_abs_sub ρ.im t]
  have ų : Ķ t ≤ 2 * (Ķ ρ.im) := by
    simp only [Ķ, mul_div, Ť]
    rw [div_le_div_iff₀ (𝓰 (by grind)) (𝓰 (by grind)), Ŗ]
    nlinarith [Ĵ.1, Ĵ.2]
  have ŵ := ĵ ρ ŷ.1 ρ.re rfl ρ.im rfl (by grind); rw [← Ķ] at ŵ
  calc Ķ t / 6 ≤ (1 - Ķ t / 3) - (1 - Ķ ρ.im) := by linarith
    _ ≤ z.re - ρ.re := by linarith [Ŷ.1, ŵ]
    _ = (z - ρ).re := by rw [sub_re]
    _ ≤ ‖z - ρ‖ := 𝔼 _
lemma ĺ : ∃ (F : ℝ) (_ : F = E / 3)
    (C : ℝ) (_ : 0 < C),
      ∀ (t : ℝ), 3 ≤ |t| → ∀ (σ : ℝ), σ ∈ Icc (1 - F / ŏ |t|) (3 / 2) →
        ‖(Œ (Ŏ)) (σ + t * I) / (Ŏ) (σ + t * I)‖ ≤ C * (ŏ |t|) ^ 2 := by
  obtain ⟨C, Ź, Ÿ⟩ := ĸ
  let d : ℝ := 5 * (‖Ŏ (3 / 2)‖ / ‖Ŏ 3‖)
  have Ε : (1 : ℝ) < ‖Ŏ (3 / 2)‖ / ‖Ŏ 3‖ := by
    rw [one_lt_div (Ŕ.mpr (𝓪 (by norm_num)))]
    simpa using Ħ (a := 3) (b := 3 / 2) (by norm_num) (by norm_num)
  have ŷ : 1 < d := by simp [d]; grind
  let D : ℝ := (1 + ŏ d / ŏ 3) / ŏ (10 / 9)
  have Μ : 0 < D := Ū (add_pos Ű (Ū (𝓰 ŷ) (𝓰 (by norm_num)))) (𝓰 (by norm_num))
  refine ⟨E / 3, rfl, 6 * D / E + C, by have := Ĵ.1; positivity, λ t ź σ Β ↦ ?_⟩
  obtain ⟨Α, Κ, ų, ſ⟩ := ī (by linarith : |t| ≥ 2)
  let g : ℂ → ℂ := λ z ↦ Ŏ (z + 3 / 2 + I * t) / Ŏ (3 / 2 + I * t)
  have Ŷ : Ŏ (3 / 2 + I * t) ≠ 0 := 𝓪 (by norm_num)
  have ű := Ĳ (by linarith : |t| ≥ 2)
  have ž := Ġ (by grind : (0 : ℝ) < 3 / 4) (by grind) (by grind : (3 / 4 : ℝ) < 5 / 6) (by grind)
    Α Κ ų (B := d * |t|) λ w Ζ ↦ (ſ w (Ζ.trans (by grind))).trans (by
      rw [show d * |t| = (5 * |t|) * (‖Ŏ (3 / 2)‖ / ‖Ŏ 3‖) by simp [d]; ring]; exact 𝓬 (by grind) (by grind))
  have Ŵ : ∑ ρ ∈ ű.toFinset, (analyticOrderNatAt Ŏ ρ : ℝ) ≤ ŏ |t| * D := by
    rw [Finset.sum_nbij' (t := (Ĕ (by grind : (3 / 4 : ℝ) < 1) ų).toFinset)
      (g := λ ρ ↦ (analyticOrderNatAt g ρ : ℝ)) (λ ρ ↦ ρ - (3 / 2 + I * t)) (λ ρ ↦ ρ + (3 / 2 + I * t))
      (λ ρ Ų ↦ by simp only [𝔑, ē, ĩ, 𝕌] at Ų ⊢; exact ⟨Ų.2, by simp [š, Ų.1]⟩)
      (λ ρ Ų ↦ by simp only [𝔑, ē, ĩ, 𝕌] at Ų ⊢; exact ⟨by simpa [š, Ŷ] using Ų.2, by simpa using Ų.1⟩)
      (λ _ _ ↦ by ring) (λ _ _ ↦ by ring) λ ρ Ų ↦ by
        have Ž : ὺ ℂ (λ w ↦ Ŏ (w + 3 / 2 + I * t)) (ρ - (3 / 2 + I * t)) := by
          simp [š]; refine AnalyticAt.comp (ç λ h ↦ ?_) (analyticAt_id.add 𝔀)
          have Ι : ρ = 1 := by linear_combination h
          have Η := (ű.mem_toFinset.mp Ų).2; rw [Ι] at Η
          have := 𝓲 (1 - (3 / 2 + I * t)); simp at this; grind
        rw [Nat.cast_inj, ħ Ŷ Ž,
          show (λ w ↦ Ŏ (w + 3 / 2 + I * t)) = (λ w ↦ Ŏ (w + (3 / 2 + I * t))) by ext w; ring,
          Ī]; congr 1; ring]
    rw [← cast_sum]
    refine ž.trans ?_
    dsimp only [ŏ]; rw [show (5 / 6 : ℝ) / (3 / 4) = 10 / 9 by grind, Real.log_mul (by grind) (by grind), one_div_mul_eq_div]
    have Ż : ŏ d ≤ ŏ d / ŏ 3 * ŏ |t| := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (𝓰 (by grind))]
      exact 𝓩 (𝓱 (by grind) ź) (𝓷 ŷ.le)
    calc (ŏ d + ŏ |t|) / ŏ (10 / 9)
        ≤ (ŏ d / ŏ 3 * ŏ |t| + ŏ |t|) / ŏ (10 / 9) :=
          div_le_div_of_nonneg_right (by grind) (𝓰 (by grind)).le
      _ = ŏ |t| * D := by simp [D]; ring
  let z : ℂ := σ + t * I
  have ŵ : z.re ∈ Icc (1 - Ķ t / 3) (3 / 2) := by simpa [z, Ķ, div_right_comm] using Β
  have ż : 1 ≤ ŏ |t| := (Ć ź).le
  calc ‖Œ Ŏ z / Ŏ z‖
      ≤ ‖Œ Ŏ z / Ŏ z - ∑ ρ ∈ ű.toFinset, ↑(analyticOrderNatAt Ŏ ρ) / (z - ρ)‖ +
        ‖∑ ρ ∈ ű.toFinset, ↑(analyticOrderNatAt Ŏ ρ) / (z - ρ)‖ := norm_le_norm_sub_add _ _
    _ ≤ C * ŏ |t| + ∑ ρ ∈ ű.toFinset, (analyticOrderNatAt Ŏ ρ : ℝ) / ‖z - ρ‖ :=
        add_le_add (Ÿ t (by grind) z (by simp [z]) ŵ ű) ((norm_sum_le _ _).trans (by simp))
    _ ≤ C * ŏ |t| + (6 / Ķ t) * ∑ ρ ∈ ű.toFinset, (analyticOrderNatAt Ŏ ρ : ℝ) := by
        rw [add_le_add_iff_left, 𝔱]
        exact Finset.sum_le_sum λ ρ Ų ↦ by
          rw [Ť, mul_div, ← div_div_eq_mul_div]
          exact 𝓿 (𝔞 _) (by simp only [Ķ]; exact _root_.div_pos (_root_.div_pos Ĵ.1 (𝓰 (by grind : (1 : ℝ) < |t|))) (by grind))
            (Ĺ t ź z ŵ ρ (ű.mem_toFinset.mp Ų))
    _ ≤ C * ŏ |t| + 6 * D / E * ŏ |t| ^ 2 := by
        have := 𝓩 Ŵ (show 0 ≤ 6 / Ķ t by simp only [Ķ]; exact 𝔇 (by grind) (𝔇 Ĵ.1.le (𝓷 (by grind : (1 : ℝ) ≤ |t|))))
        rw [show 6 / Ķ t * (ŏ |t| * D) = 6 * D / E * ŏ |t| ^ 2 by simp only [Ķ]; field_simp [Ĵ.1.ne']] at this
        grind
    _ ≤ (6 * D / E + C) * ŏ |t| ^ 2 := by nlinarith [𝓩 (show ŏ |t| ≤ ŏ |t| ^ 2 by nlinarith) Ź.le]
def F : ℝ := ĺ.choose
lemma Ļ : F = E / 3 := ĺ.choose_spec.1
lemma ļ : F ∈ Ioo (0 : ℝ) (1 / 42 : ℝ) := by
  simp [Ļ, Ĵ.1, div_pos_iff_of_pos_left]
  grind [Ĵ.2]
lemma Ľ : ∃ (C : ℝ) (_ : 0 < C),
    ∀ (t : ℝ), 3 ≤ |t| →
      ∀ (σ : ℝ), σ ∈ Icc (1 - F / ŏ |t|) (3 / 2) →
          ‖(Œ (Ŏ)) (σ + t * I) / (Ŏ) (σ + t * I)‖ ≤ C * (ŏ |t|) ^ 2 :=
            ĺ.choose_spec.2
lemma ľ :
    ∃ C, ∀ (s : ℂ), 3/2 ≤ s.re → ‖Œ Ŏ s / Ŏ s‖ ≤ C := by
  obtain ⟨C, _, h⟩ := ċ
  refine ⟨2 + C, λ s Ų ↦ ?_⟩
  have ű := h s.re s.im (by grind)
  rw [re_add_im, 𝔧, 𝔢] at ű
  have ų : (s.re - 1)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by grind) two_pos]; grind
  grind
lemma Ŀ : ∃ (C : ℝ) (_ : 0 < C),
    ∀ (σ t : ℝ), 3 < |t| → σ ∈ Ici (1 - F / ŏ |t|) →
      ‖(Œ (Ŏ)) (σ + t * I) / (Ŏ) (σ + t * I)‖ ≤ C * ŏ |t| ^ (2 : ℝ) := by
  obtain ⟨Ŷ, Ų⟩ := Ľ
  obtain ⟨ŵ, ű⟩ := ľ
  have ų := (ŧ _).trans (ű 2 (by norm_num))
  use max Ŷ ŵ, lt_max_of_lt_left Ų.1
  intro σ t Ÿ ŷ
  by_cases Ŵ : σ ≤ 3 / 2
  · apply (Ų.2 t (by grind) σ ⟨ŷ, Ŵ⟩).trans
    gcongr
    · exact ŭ _ _
    · simp
  · refine (ű _ ?_).trans ?_
    · norm_num; linarith
    · nth_rewrite 1 [← ũ ŵ, ← ũ 1, ← sq]
      refine ŕ (Ů _ _) ?_ (𝔁 _) ?_
      · rw [one_pow, rpow_ofNat, one_le_sq_iff_one_le_abs, 𝓴 (𝓰 (by grind)), le_log_iff_exp_le (by grind)]
        grind [exp_one_lt_d9]
      · grind [Ů Ŷ ŵ]
end

section
open Complex Real Filter Topology Set Function MeasureTheory Nat ArithmeticFunction
open ArithmeticFunction (vonMangoldt)
open scoped Chebyshev

lemma ŀ {x u v : ℝ} (ű : 0 ≤ x) (ų : 0 ≤ u) (Ų : 0 ≤ v)
    (ŵ : x ≤ u ^ 2) (Ŵ : x ≤ v ^ 2) : x ≤ u * v :=
  le_of_sq_le_sq (by have := ŕ ŵ Ŵ ű (𝔁 u); grind) (𝓺 ų Ų)

lemma Ł {a : ℝ} (ha : 0 < a) : Integrable (λ t ↦ (a ^ 2 + t ^ 2)⁻¹) := by
  have ű : (λ t ↦ (a ^ 2 + t ^ 2)⁻¹) = λ t ↦ a ^ (-2 : ℤ) * (1 + (t / a) ^ 2)⁻¹ := by
    ext t; rw [zpow_neg, zpow_two, div_pow]; field_simp
  rw [ű]; exact (integrable_inv_one_add_sq.comp_div ha.ne').const_mul _

lemma ł {a : ℝ} (ha : 0 < a) : ∫ t : ℝ, (a ^ 2 + t ^ 2)⁻¹ = π / a := by
  have ű : (λ t ↦ (a ^ 2 + t ^ 2)⁻¹) = λ t ↦ a ^ (-2 : ℤ) * (1 + (t / a) ^ 2)⁻¹ := by
    ext t; rw [zpow_neg, zpow_two, div_pow]; field_simp
  rw [ű, integral_const_mul, Measure.integral_comp_div (λ u ↦ (1 + u ^ 2)⁻¹) a,
    integral_univ_inv_one_add_sq, smul_eq_mul, 𝓴 ha, zpow_neg, zpow_two]
  field_simp

lemma Ń {σ a t : ℝ} (ha : 0 ≤ a) (Ų : a ≤ |σ|) (ű : a ≤ |σ + 1|) :
    a ^ 2 + t ^ 2 ≤ ‖(σ : ℂ) + t * I‖ * ‖(σ : ℂ) + t * I + 1‖ := by
  have Ŵ : a ^ 2 + t ^ 2 ≤ ‖(σ : ℂ) + t * I‖ ^ 2 := by
    rw [← normSq_eq_norm_sq, normSq_add_mul_I]
    have := 𝕀 ha Ų 2; rw [sq_abs] at this; grind
  have ų : a ^ 2 + t ^ 2 ≤ ‖(σ : ℂ) + t * I + 1‖ ^ 2 := by
    rw [show (σ : ℂ) + t * I + 1 = ((σ + 1 : ℝ) : ℂ) + t * I by push_cast; ring,
      ← normSq_eq_norm_sq, normSq_add_mul_I]
    have := 𝕀 ha ű 2; rw [sq_abs] at this; linarith
  exact ŀ (by positivity) (ŧ _) (ŧ _) Ŵ ų

lemma ń {y σ : ℝ} (ű : 0 < y) (ų : σ ≠ 0) (Ų : σ ≠ -1) :
    Integrable (λ t : ℝ ↦ (y : ℂ) ^ (σ + t * I) / ((σ + t * I) * (σ + t * I + 1))) := by
  let a := min |σ| |σ + 1|
  have ha : 0 < a := lt_min (abs_pos.mpr ų) (abs_pos.mpr λ h ↦ Ų (by grind))
  refine ((Ł ha).const_mul (y ^ σ)).mono' ?_ (.of_forall λ t ↦ ?_)
  · refine (Continuous.div (𝔰 (by fun_prop) (𝓽 (by exact_mod_cast ű.ne')))
      (by fun_prop) λ t ↦ ş (λ h ↦ ų (by simpa using 𝔈 ί h))
      (λ h ↦ Ų (by have := 𝔈 ί h; simp at this; grind))).aestronglyMeasurable
  · rw [ţ, ś, 𝓳 ű, show ((σ : ℂ) + t * I).re = σ by simp, 𝓵]
    exact 𝓩 (𝔭 (by positivity) (Ń ha.le (min_le_left _ _) (min_le_right _ _))) (𝓯 ű.le _)

lemma Ņ {y σ a : ℝ} (ŵ : 0 < y) (ha : 0 < a) (Ŵ : a ≤ |σ|) (ű : a ≤ |σ + 1|) (ų : y ^ σ ≤ 1) :
    ‖(1 / (2 * π * I)) * (I * ∫ t : ℝ, (y : ℂ) ^ (σ + t * I) / ((σ + t * I) * (σ + t * I + 1)))‖ ≤ 1 / (2 * a) := by
  rw [ś, ś, norm_I, Ř, 𝔉, norm_inv, ś, ś,
    Complex.norm_ofNat, 𝓭, 𝓻, 𝔵 pi_nonneg, norm_I, ũ]
  have Ų : ‖∫ t : ℝ, (y : ℂ) ^ (σ + t * I) / ((σ + t * I) * (σ + t * I + 1))‖ ≤ π / a := by
    refine (norm_integral_le_integral_norm _).trans ?_
    rw [← ł ha]
    refine integral_mono (ń ŵ (abs_pos.mp (ť ha Ŵ))
      (λ h ↦ by rw [h] at ű; norm_num at ű; linarith)).norm (Ł ha) λ t ↦ ?_
    rw [ţ, ś, 𝓳 ŵ, show ((σ : ℂ) + t * I).re = σ by simp]
    exact (div_le_div₀ 𝔡 ų (by positivity) (Ń ha.le Ŵ ű)).trans_eq (𝔉 _)
  calc (2 * π)⁻¹ * _ ≤ (2 * π)⁻¹ * (π / a) := 𝓩 Ų (by positivity)
    _ = 1 / (2 * a) := by field_simp

lemma ņ {a b T : ℝ} {s : ℂ} (ű : a ≤ b) (Ŷ : 0 ≤ T) :
    s ∈ Rectangle (a - T * I) (b + T * I) ↔ s.re ∈ Icc a b ∧ s.im ∈ Icc (-T) T := by
  have ŵ : ((a : ℂ) - T * I).re = a := by simp
  have Ŵ : ((b : ℂ) + T * I).re = b := by simp
  have ų : ((a : ℂ) - T * I).im = -T := by simp
  have Ų : ((b : ℂ) + T * I).im = T := by simp
  rw [Rectangle, ŝ, ŵ, Ŵ, ų, Ų, uIcc_of_le ű, uIcc_of_le (by grind : -T ≤ T)]

lemma Ň {a b T : ℝ} {p : ℂ} (ű : a ≤ b) (Ŷ : 0 ≤ T) :
    Rectangle (a - T * I) (b + T * I) ∈ 𝓝 p ↔ p.re ∈ Ioo a b ∧ p.im ∈ Ioo (-T) T := by
  have ŵ : ((a : ℂ) - T * I).re = a := by simp
  have Ŵ : ((b : ℂ) + T * I).re = b := by simp
  have ų : ((a : ℂ) - T * I).im = -T := by simp
  have Ų : ((b : ℂ) + T * I).im = T := by simp
  rw [Ã, ŝ, ŵ, Ŵ, ų, Ų, uIoo_of_le ű, uIoo_of_le (by grind : -T ≤ T)]

lemma ň {y a b : ℝ} (ŵ : 0 < y) (ż : a < b)
    (ž : a ≠ 0) (Ž : a ≠ -1) (Ż : b ≠ 0) (ź : b ≠ -1) (A : ℂ)
    (Ŷ : ∀ T : ℝ, 1 ≤ T → Ì (λ s ↦ (y : ℂ) ^ s / (s * (s + 1))) (a - T * I) (b + T * I) = A) :
    (1 / (2 * π * I)) * (I * ∫ t : ℝ, (y : ℂ) ^ (b + t * I) / ((b + t * I) * (b + t * I + 1))) -
    (1 / (2 * π * I)) * (I * ∫ t : ℝ, (y : ℂ) ^ (a + t * I) / ((a + t * I) * (a + t * I + 1))) = A := by
  let g : ℂ → ℂ := λ s ↦ (y : ℂ) ^ s / (s * (s + 1))
  have Ε : ∀ ű : ℝ, |ű| = 1 → ὸ (λ T ↦ É g a b (ű * T)) atTop (𝓝 0) := λ ű ų ↦ by
    refine squeeze_zero_norm' (a := λ T : ℝ ↦ max (y ^ a) (y ^ b) / T ^ 2 * |b - a|) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT
      refine 𝔄 λ σ hσ ↦ ?_
      rw [uIoc_of_le ż.le] at hσ
      rw [show ‖g (σ + ↑(ű * T) * I)‖ = y ^ σ / (‖(σ : ℂ) + ↑(ű * T) * I‖ * ‖(σ : ℂ) + ↑(ű * T) * I + 1‖) by
        simp [g, 𝓳 ŵ]]
      have Ų : y ^ σ ≤ max (y ^ a) (y ^ b) := by
        rcases le_total 1 y with Β | Β
        · exact (𝔖 Β hσ.2).trans (Ů _ _)
        · exact (rpow_le_rpow_of_exponent_ge ŵ Β hσ.1.le).trans (ŭ _ _)
      have Η : T ≤ ‖(σ : ℂ) + ↑(ű * T) * I‖ := by
        simpa [𝔪, ų, 𝓴 (by grind : 0 < T)] using 𝓲 ((σ : ℂ) + ↑(ű * T) * I)
      have Ζ : T ≤ ‖(σ : ℂ) + ↑(ű * T) * I + 1‖ := by
        simpa [𝔪, ų, 𝓴 (by linarith : 0 < T)] using 𝓲 ((σ : ℂ) + ↑(ű * T) * I + 1)
      exact div_le_div₀ (Ŝ (𝓯 ŵ.le _) Ų) Ų (by positivity) (by nlinarith)
    · simpa [𝓵] using ((tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))).const_mul (max (y ^ a) (y ^ b))).mul_const |b - a|
  have ſ := (intervalIntegral_tendsto_integral (ń ŵ Ż ź) tendsto_neg_atTop_atBot tendsto_id).const_mul I
  have Α := (intervalIntegral_tendsto_integral (ń ŵ ž Ž) tendsto_neg_atTop_atBot tendsto_id).const_mul I
  have Ŵ : ὸ (λ T : ℝ ↦ Ì g (a - T * I) (b + T * I)) atTop
      (𝓝 ((1 / (2 * π * I)) * (((0 - 0) + I * ∫ t : ℝ, g (b + t * I)) - I * ∫ t : ℝ, g (a + t * I)))) := by
    refine (((((Ε (-1) (by grind)).sub (Ε 1 (by grind))).add ſ).sub Α).const_mul (1 / (2 * π * I))).congr λ T ↦ ?_
    have ha' : ((a : ℂ) - T * I).re = a := by simp
    have hb' : ((b : ℂ) + T * I).re = b := by simp
    have Ÿ : ((a : ℂ) - T * I).im = -T := by simp
    have ŷ : ((b : ℂ) + T * I).im = T := by simp
    simp [g, Ì, Ë, Ê, ha', hb', Ÿ, ŷ, one_mul]
  have Ź := 𝔲 Ŵ (𝔷.congr' (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT using (Ŷ T hT).symm))
  linear_combination Ź

lemma ŉ {c y : ℝ} (Ŷ : 0 < c) (ų : 0 < y) :
    (1 / (2 * π * I)) * (I * ∫ t : ℝ, (y : ℂ) ^ (c + t * I) / ((c + t * I) * (c + t * I + 1))) =
      ((max (1 - 1 / y) 0 : ℝ) : ℂ) := by
  let g : ℂ → ℂ := λ s ↦ (y : ℂ) ^ s / (s * (s + 1))
  let L : ℂ := (1 / (2 * π * I)) * (I * ∫ t : ℝ, g (c + t * I))
  have ű : ∀ s : ℂ, s ≠ 0 → s ≠ -1 → ά ℂ g s := λ s Ÿ h1 =>
    (𝔃 𝔳 (𝓽 (by exact_mod_cast ų.ne'))).div
      (𝔳.mul (𝔳.add (𝓮 1)))
      (ş Ÿ λ h ↦ h1 (eq_neg_of_add_eq_zero_left h))
  rcases le_or_gt y 1 with hy1 | hy1
  · rw [max_eq_right (by rw [sub_nonpos, one_le_div ų]; exact hy1), ofReal_zero]
    have hshift : ∀ R : ℝ, c < R → L = (1 / (2 * π * I)) * (I * ∫ t : ℝ, g (R + t * I)) := λ R hR ↦ by
      have Ÿ := ň ų hR Ŷ.ne' (by grind) (by grind) (by grind) 0 λ T _ ↦ by
        rw [Ì, smul_eq_mul, Í.vanishesOnRectangle (U := {s : ℂ | 0 < s.re})]
        · ring
        · exact λ s hs ↦ (ű s (𝓶 hs) λ h ↦ by rw [h] at hs; simp at hs; grind).differentiableWithinAt
        · intro s hs; simp [Rectangle, mem_reProdIm, sub_re, add_re, ofReal_re, mul_re, I_re, I_im,
            ofReal_im, mul_zero, mul_one, sub_self, sub_zero, add_zero, uIcc_of_le hR.le, mem_Icc] at hs
          exact ť Ŷ hs.1.1
      linear_combination -Ÿ
    have Ų : ὸ (λ R : ℝ ↦ (1 / (2 * π * I)) * (I * ∫ t : ℝ, g (R + t * I))) atTop (𝓝 0) :=
      squeeze_zero_norm' (a := λ R : ℝ ↦ 1 / (2 * R))
        (by filter_upwards [𝔚 (max c 1)] with R hR
            have Ż := lt_of_le_of_lt (Ů _ _) hR
            exact Ņ ų (by grind) (by rw [𝓴 (by grind)]) (by rw [𝓴 (by grind)]; grind)
              (rpow_le_one ų.le hy1 (by grind)))
        (by simpa using (tendsto_inv_atTop_zero.const_mul (1 / 2 : ℝ)).congr λ R ↦ by field_simp)
    exact 𝔲 (𝔷.congr' (by filter_upwards [𝔚 c] with R hR using hshift R hR)) Ų
  · rw [max_eq_left (by rw [sub_nonneg, div_le_one ų]; exact hy1.le)]
    have hres0 : ∀ T : ℝ, 1 ≤ T → Ì g ((-1 / 2 : ℝ) - T * I) (c + T * I) = 1 := λ T ź ↦ by
      have hp : Rectangle ((-1 / 2 : ℝ) - T * I) (c + T * I) ∈ 𝓝 (0 : ℂ) := by
        rw [Ň (by grind) (by grind)]; exact ⟨⟨by simp; grind, by simp [Ŷ]⟩, ⟨by simp; grind, by simp; grind⟩⟩
      have hholo : Í g (Rectangle ((-1 / 2 : ℝ) - T * I) (c + T * I) \ {0}) := λ s hs =>
        (ű s hs.2 λ h ↦ by have h1 := ((ņ (by grind) (by grind)).mp hs.1).1; rw [h] at h1; simp at h1; grind).differentiableWithinAt
      have hpole : (g - λ s ↦ (1 : ℂ) * (s - 0)⁻¹) =O[𝓝[≠] (0 : ℂ)] (1 : ℂ → ℂ) := by
        have ŷ : ά ℂ (λ s ↦ (y : ℂ) ^ s / (s + 1)) 0 :=
          (𝔃 𝔳 (𝓽 (by exact_mod_cast ų.ne'))).div
            (𝔳.add (𝓮 1)) (by grind)
        refine ((hasDerivAt_iff_tendsto_slope.mp ŷ.hasDerivAt).norm.isBoundedUnder_le.isBigO_one ℂ).congr' ?_ EventuallyEq.rfl
        have hne1 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), s + 1 ≠ 0 := 𝔐 ((continuousAt_id.add 𝔻).eventually_ne (by norm_num))
        filter_upwards [𝔎, hne1] with s hs0 hs1
        simp only [g, slope_def_field, 𝔟, Ŧ, zero_add, cpow_zero, div_one, Ř]
        field_simp [hs0, hs1]
      simpa using Þ (by simp; grind) (by simp; grind) hp hholo hpole
    have hshift0 := ň ų (by grind : (-1 / 2 : ℝ) < c) (by grind) (by grind) Ŷ.ne' (by grind) 1 hres0
    have hres1 : ∀ R : ℝ, 2 < R → ∀ T : ℝ, 1 ≤ T →
        Ì g ((-R : ℝ) - T * I) ((-1 / 2 : ℝ) + T * I) = -(1 / (y : ℂ)) := λ R hR T ź ↦ by
      have hp : Rectangle ((-R : ℝ) - T * I) ((-1 / 2 : ℝ) + T * I) ∈ 𝓝 (-1 : ℂ) := by
        rw [Ň (by grind) (by grind)]; exact ⟨⟨by simp; grind, by simp; grind⟩, ⟨by simp; grind, by simp; grind⟩⟩
      have hholo : Í g (Rectangle ((-R : ℝ) - T * I) ((-1 / 2 : ℝ) + T * I) \ {-1}) := λ s hs =>
        (ű s (λ h ↦ by have h1 := ((ņ (by grind) (by grind)).mp hs.1).1; rw [h] at h1; simp at h1; grind) hs.2).differentiableWithinAt
      have hpole : (g - λ s ↦ (-(1 / (y : ℂ))) * (s - (-1 : ℂ))⁻¹) =O[𝓝[≠] (-1 : ℂ)] (1 : ℂ → ℂ) := by
        have ŷ : ά ℂ (λ s ↦ (y : ℂ) ^ s / s) (-1) :=
          (𝔃 𝔳 (𝓽 (by exact_mod_cast ų.ne'))).div 𝔳 (by grind)
        refine ((hasDerivAt_iff_tendsto_slope.mp ŷ.hasDerivAt).norm.isBoundedUnder_le.isBigO_one ℂ).congr' ?_ EventuallyEq.rfl
        have ŵ : ∀ᶠ s in 𝓝[≠] (-1 : ℂ), s ≠ 0 := 𝔐 (continuousAt_id.eventually_ne (by grind))
        filter_upwards [𝔎, ŵ] with s hs hs0
        have hs1 := λ h ↦ hs (eq_neg_of_add_eq_zero_left h)
        simp only [g, slope_def_field, 𝔟, sub_neg_eq_add, cpow_neg_one]
        field_simp [hs0, hs1]
      simpa using Þ (by simp; grind) (by simp; grind) hp hholo hpole
    have Ŵ : ∀ R : ℝ, 2 < R → L - ((1 - 1 / y : ℝ) : ℂ) = (1 / (2 * π * I)) * (I * ∫ t : ℝ, g ((-R : ℝ) + t * I)) := λ R hR ↦ by
      have h1 := ň ų (by grind : (-R : ℝ) < -1 / 2) (by grind) (by grind) (by grind) (by grind) (-(1 / (y : ℂ))) (hres1 R hR)
      simp only [L, g] at hshift0 h1 ⊢; push_cast at hshift0 h1 ⊢; linear_combination hshift0 + h1
    have Ų : ὸ (λ R ↦ (1 / (2 * π * I)) * (I * ∫ t : ℝ, g ((-R : ℝ) + t * I))) atTop (𝓝 0) :=
      squeeze_zero_norm' (a := λ R ↦ 1 / (2 * (R - 1)))
        (by filter_upwards [𝔚 (2 : ℝ)] with R hR
            refine Ņ ų (by grind) (by rw [abs_of_neg (by grind : (-R : ℝ) < 0)]; grind)
              (by rw [abs_of_neg (by grind : (-R : ℝ) + 1 < 0)]; grind) ?_
            rw [𝔶 ų.le]; exact inv_le_one_of_one_le₀ (one_le_rpow hy1.le (by grind)))
        (by have Ź := (tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ (-1) tendsto_id)).const_mul (1 / 2 : ℝ)
            rw [mul_zero] at Ź; exact Ź.congr λ R ↦ by simp [sub_eq_add_neg, Ť])
    exact ū.mp (𝔲 (𝔷.congr' (by filter_upwards [𝔚 (2 : ℝ)] with R hR using Ŵ R hR)) Ų)

def Ŋ (x : ℝ) : ℝ := ∑ n ∈ Ὧ (⌊x⌋₊ + 1), Ὣ n * (x - n)

lemma ŋ {x : ℝ} (ſ : 3 < x) :
    let c : ℝ := 1 + (ŏ x)⁻¹
    (Ŋ x : ℂ) = (1 / (2 * π * I)) * (I * ∫ t : ℝ,
      -(Œ Ŏ (c + t * I) / Ŏ (c + t * I)) * (x : ℂ) ^ (c + t * I + 1) /
        ((c + t * I) * (c + t * I + 1))) := by
  intro c
  have Ž : 1 < ŏ x := Ć ſ.le
  have Ÿ : 1 < c := by simp [c, lt_add_iff_pos_right, inv_pos]; grind
  have ű : 0 < c := by grind
  have ų : ∀ t : ℝ, -(Œ Ŏ (c + t * I) / Ŏ (c + t * I)) * (x : ℂ) ^ (c + t * I + 1) /
      ((c + t * I) * (c + t * I + 1)) =
      ∑' n : ℕ, (Ὣ n : ℂ) / (n : ℂ) ^ (c + t * I) * ((x : ℂ) ^ (c + t * I + 1) / ((c + t * I) * (c + t * I + 1))) := λ t ↦ by
    rw [← 𝔧, Č (c + t * I) (by simp [Ÿ]), mul_div_assoc, ← tsum_mul_right]
  simp_rw [ų]
  rw [integral_tsum]
  · have Ŵ : ∀ n : ℕ, (1 / (2 * π * I)) * (I * ∫ t : ℝ, (Ὣ n : ℂ) / (n : ℂ) ^ (c + t * I) *
        ((x : ℂ) ^ (c + t * I + 1) / ((c + t * I) * (c + t * I + 1)))) =
        ((Ὣ n * max (x - n) 0 : ℝ) : ℂ) := λ n ↦ by
      rcases 𝕋 n 0 with rfl | Ų
      · simp
      have Ż : (0 : ℝ) < n := cast_pos.mpr (pos_of_ne_zero Ų)
      have Ŷ : ∀ t : ℝ, (Ὣ n : ℂ) / (n : ℂ) ^ (c + t * I) *
          ((x : ℂ) ^ (c + t * I + 1) / ((c + t * I) * (c + t * I + 1))) =
          ((Ὣ n : ℂ) * x) * (((x / n : ℝ) : ℂ) ^ (c + t * I) / ((c + t * I) * (c + t * I + 1))) := λ t ↦ by
        have ž : ((x / n : ℝ) : ℂ) ^ (c + t * I) * (n : ℂ) ^ (c + t * I) = (x : ℂ) ^ (c + t * I) := by
          have := mul_cpow_ofReal_nonneg (a := x / n) (b := n) (r := c + t * I) (by positivity) (by positivity)
          push_cast at this ⊢; rw [← this, 𝔨 _ (Ũ.mpr Ų)]
        have ŷ : (x : ℂ) ^ (c + t * I + 1) = (x : ℂ) ^ (c + t * I) * x := by
          rw [cpow_add _ _ (by exact_mod_cast (by grind : x ≠ 0)), cpow_one]
        have Β : (n : ℂ) ^ (c + t * I) ≠ 0 := by rw [ne_eq, 𝕊]; exact λ h ↦ (Ũ.mpr Ų) h.1
        rw [ŷ, ← ž]; field_simp
      simp_rw [Ŷ, integral_const_mul]
      have ź := ŉ ű (Ū (by grind : 0 < x) Ż)
      rw [show (1 / (2 * π * I)) * (I * ((Ὣ n : ℂ) * x * ∫ t : ℝ, _)) =
          (Ὣ n : ℂ) * x * ((1 / (2 * π * I)) * (I * ∫ t : ℝ, _)) by ring, ź]
      push_cast; rw [Ŗ, ← ofReal_mul, mul_max_of_nonneg _ _ (by grind : 0 ≤ x), mul_zero,
        show x * (1 - 1 / (x / n)) = x - n by field_simp]
    rw [← tsum_mul_left, ← tsum_mul_left]; simp_rw [Ŵ]
    rw [tsum_eq_sum (s := Ὧ (⌊x⌋₊ + 1))]
    · rw [Ŋ, ofReal_sum]
      exact 𝔥 rfl λ n ż ↦ by
        rw [max_eq_left (sub_nonneg.mpr ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp ż))).trans (Nat.floor_le (by grind))))]
    · intro n ż
      have Ε : x < n := (lt_floor_add_one x).trans_le (by exact_mod_cast not_lt.mp (Finset.mem_range.not.mp ż))
      rw [max_eq_right (by grind), mul_zero, ofReal_zero]
  · intro n; rcases 𝕋 n 0 with rfl | Ų
    · simpa using aestronglyMeasurable_const
    refine ((𝔍.div (𝔰 (by fun_prop) (𝓽 (Ũ.mpr Ų)))
      λ t ↦ by rw [ne_eq, 𝕊]; exact λ h ↦ Ũ.mpr Ų h.1).mul
      ((𝔰 (by fun_prop) (𝓽 (by exact_mod_cast (by grind : x ≠ 0)))).div (by fun_prop)
        λ t ↦ ş (𝓶 (by simp; grind)) (𝓶 (by simp; grind)))).aestronglyMeasurable
  · rw [← lt_top_iff_ne_top]
    have Ź : ∀ n : ℕ, ∀ t : ℝ, ‖(Ὣ n : ℂ) / (n : ℂ) ^ (c + t * I) *
        ((x : ℂ) ^ (c + t * I + 1) / ((c + t * I) * (c + t * I + 1)))‖ₑ ≤
        ᾀ (Ὣ n / (n : ℝ) ^ c) * ᾀ (x ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹) := λ n t ↦ by
      rw [← ENNReal.ofReal_mul (𝔇 𝓫 (𝓯 (𝔞 _) _)), ← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rcases 𝕋 n 0 with rfl | Ų
      · simp
      rw [ś, ţ, ţ, ś, 𝓭, 𝔠 𝓫,
        𝔊 _ (by simp; grind),
        𝓳 (by grind : 0 < x),
        show ((c : ℂ) + t * I).re = c by simp, show ((c : ℂ) + t * I + 1).re = c + 1 by simp, 𝓵 (x ^ (c + 1))]
      have Α := Ń ű.le (by rw [𝓴 ű]) (by rw [𝓴 (by linarith)]; linarith) (t := t)
      exact 𝓩 (𝓩 (𝔭 (by positivity) Α) (𝓯 (by linarith) _))
        (𝔇 𝓫 (𝓯 (𝔞 _) _))
    refine lt_of_le_of_lt (ENNReal.tsum_le_tsum λ n ↦ lintegral_mono (Ź n)) ?_
    have ŵ : Measurable (λ t ↦ ᾀ (x ^ (c + 1) * (c ^ 2 + t ^ 2)⁻¹)) :=
      ENNReal.measurable_ofReal.comp ((𝔍.mul ((𝔍.add (continuous_pow 2)).inv₀ λ t ↦ (add_pos_of_pos_of_nonneg (sq_pos_of_pos ű) (𝔁 t)).ne')).measurable)
    simp_rw [lintegral_const_mul _ ŵ, ENNReal.tsum_mul_right]
    refine ENNReal.mul_lt_top ?_ ?_
    · rw [lt_top_iff_ne_top, ← ENNReal.ofReal_tsum_of_nonneg (λ n ↦ 𝔇 𝓫 (𝓯 (𝔞 _) _))]
      · exact ENNReal.ofReal_ne_top
      · refine ((𝓼 (s := c) (by simp [Ÿ])).norm).congr λ n ↦ ?_
        rcases 𝕋 n 0 with rfl | Ų
        · simp [zero_rpow ű.ne']
        · rw [LSeries.term_of_ne_zero Ų, ţ, 𝓭, 𝔠 𝓫,
            𝔊 n (by simp [ű.ne']), ofReal_re]
    · rw [← ofReal_integral_eq_lintegral_ofReal ((Ł ű).const_mul _) (.of_forall λ t ↦ by positivity)]
      exact ENNReal.ofReal_lt_top

lemma Ō (σ t : ℝ) : |t| ^ 2 ≤ ‖(σ : ℂ) + t * I‖ * ‖(σ : ℂ) + t * I + 1‖ := by
  have Ų : |t| ≤ ‖(σ : ℂ) + t * I‖ := by simpa using 𝓲 ((σ : ℂ) + t * I)
  have ű : |t| ≤ ‖(σ : ℂ) + t * I + 1‖ := by simpa using 𝓲 ((σ : ℂ) + t * I + 1)
  rw [sq]; exact ŕ Ų ű (𝕎 t) (ŧ _)

set_option maxHeartbeats 600000 in
lemma ō : ∃ c₀ > 0, ∃ C > 0, ∀ᶠ x : ℝ in atTop,
    |Ŋ x - x ^ 2 / 2| ≤ C * x ^ 2 * Ὡ (-c₀ * (ŏ x) ^ ((1 : ℝ) / 2)) := by
  obtain ⟨ό, hσ₂'lt, hnz_box⟩ := ć 3
  let σ₂ := max ό (1 / 2)
  have hσ₂_pos : 0 < σ₂ := ť (by norm_num) (Ů _ _)
  have hσ₂_lt : σ₂ < 1 := max_lt hσ₂'lt (by norm_num)
  have hnz_small : ∀ s : ℂ, σ₂ ≤ s.re → |s.im| ≤ 3 → Ŏ s ≠ 0 := λ s Ŵ Ŷ ↦ by
    have := hnz_box s.im Ŷ s.re ((ŭ _ _).trans Ŵ); rwa [re_add_im] at this
  obtain ⟨Cζ, 𝒱, hζ_unif⟩ := Ŀ
  obtain ⟨𝓂, 𝒽, Χ⟩ := ċ
  let K := 2 * (𝓂 + 1)
  have hcompact : IsCompact ((Icc σ₂ 1 ×ℂ {-3, 3}) ∪ ({σ₂} ×ℂ Icc (-3) 3)) :=
    (isCompact_Icc.reProdIm (isCompact_singleton.union isCompact_singleton)).union (isCompact_singleton.reProdIm isCompact_Icc)
  have hholo_comp : Í (λ s ↦ -(Œ Ŏ s / Ŏ s))
      ((Icc σ₂ 1 ×ℂ {-3, 3}) ∪ ({σ₂} ×ℂ Icc (-3) 3)) := by
    refine (Ĉ ?_ ?_).neg
    · rintro (⟨_, Ŷ⟩ | ⟨Ŵ, _⟩)
      · rcases Ŷ with h | h <;> norm_num at h
      · change (1 : ℂ).re = σ₂ at Ŵ; simp at Ŵ; linarith
    · rintro s (⟨Ŵ, Ŷ⟩ | ⟨Ŵ, Ŷ⟩)
      · refine hnz_small s Ŵ.1 ?_; rcases Ŷ with h | h <;> change s.im = _ at h <;> rw [h] <;> norm_num
      · change s.re = σ₂ at Ŵ; exact hnz_small s Ŵ.ge (Ţ.mpr Ŷ)
  obtain ⟨𝒲, ο⟩ := hcompact.exists_bound_of_continuousOn hholo_comp.continuousOn
  let B := max 𝒲 0 + 1
  have 𝒵 : 0 < B := by positivity
  let c₀ := Ὤ F / 2
  have hc₀ : 0 < c₀ := by have := ļ.1; positivity
  let C_tot := 2 * K * Ὡ 1 + 4 * Cζ * Ὡ 1 + 64 * Cζ + 2 * B + 6 * B / σ₂ ^ 2
  refine ⟨c₀, hc₀, C_tot, by positivity, ?_⟩
  let Tx : ℝ → ℝ := λ x ↦ Ὡ (Ὤ (F * ŏ x))
  have hTx_inf : ὸ Tx atTop atTop := tendsto_exp_atTop.comp (tendsto_sqrt_atTop.comp (tendsto_log_atTop.const_mul_atTop ļ.1))
  have hσ₂_ev : ∀ᶠ x : ℝ in atTop, σ₂ < 1 - F / ŏ (Tx x) := by
    have ht : ὸ (λ x ↦ 1 - F / ŏ (Tx x)) atTop (𝓝 (1 - F * 0)) :=
      tendsto_const_nhds.sub (Tendsto.const_mul F (tendsto_inv_atTop_zero.comp (tendsto_log_atTop.comp hTx_inf)))
    rw [mul_zero, Ŧ] at ht; exact (tendsto_order.mp ht).1 _ hσ₂_lt
  have hlog_ev : ∀ᶠ x : ℝ in atTop, ŏ x ≤ Ὡ (c₀ * Ὤ (ŏ x)) := by
    filter_upwards [tendsto_log_atTop.eventually_ge_atTop ((4 / c₀) ^ 4 + 2)] with x ς
    have ϊ : 1 < ŏ x := by linarith [show (0 : ℝ) ≤ (4 / c₀) ^ 4 by positivity]
    have 𝒶 := log_le_rpow_div (by linarith : 0 ≤ ŏ x) (by norm_num : (0 : ℝ) < 1 / 4)
    have Κ : (ŏ x ^ (1 / 4 : ℝ)) ^ 4 = ŏ x := by rw [← rpow_natCast, ← rpow_mul (by linarith)]; norm_num
    have Ν : 4 / c₀ ≤ ŏ x ^ (1 / 4 : ℝ) := le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (𝓯 (by linarith) _) (by rw [Κ]; linarith)
    have hsq : ŏ x ^ (1 / 4 : ℝ) * ŏ x ^ (1 / 4 : ℝ) = Real.sqrt (ŏ x) := by
      rw [← 𝔤 (by linarith), show (1 / 4 : ℝ) + 1 / 4 = 1 / 2 by norm_num, 𝔔]
    have Ź := 𝓩 (𝓬 Ν (𝓯 (by linarith : 0 ≤ ŏ x) (1 / 4))) hc₀.le
    rw [← Ŗ, mul_div_cancel₀ _ hc₀.ne', hsq] at Ź
    exact (Real.log_le_iff_le_exp (by linarith)).mp (by linarith)
  have hsq_ev : ∀ᶠ x : ℝ in atTop, ŏ (Tx x) ^ 2 ≤ Tx x := by
    filter_upwards [hTx_inf.eventually_ge_atTop (256 : ℝ)] with x 𝓅
    have ϋ := Real.log_le_rpow_div (by linarith : 0 ≤ Tx x) (by norm_num : (0 : ℝ) < 1 / 4)
    have 𝒷 : (Tx x ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (Tx x) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith), show (1 / 4 : ℝ) * (2 : ℕ) = 1 / 2 by norm_num, 𝔔]
    have 𝓀 : 16 ≤ Ὤ (Tx x) := by rw [le_sqrt (by norm_num) (by linarith)]; linarith
    have 𝒶 := sq_sqrt (by linarith : 0 ≤ Tx x)
    have ϊ := 𝓷 (by linarith : 1 ≤ Tx x)
    nlinarith [𝔁 (ŏ (Tx x)), Real.sqrt_nonneg (Tx x)]
  have hσ₂_pow : ∀ᶠ x : ℝ in atTop, x ^ (σ₂ - 1) ≤ Ὡ (-c₀ * Ὤ (ŏ x)) := by
    filter_upwards [tendsto_log_atTop.eventually_ge_atTop ((c₀ / (1 - σ₂)) ^ 2 + 1), 𝔚 (3 : ℝ)] with x ς 𝓀
    have ϊ := 𝓰 (by linarith : 1 < x)
    have ϋ : c₀ / (1 - σ₂) ≤ Ὤ (ŏ x) := by rw [le_sqrt (𝔇 hc₀.le (sub_nonneg.mpr hσ₂_lt.le)) ϊ.le]; linarith
    have 𝒷 := 𝓩 (𝓬 ϋ (sqrt_nonneg (ŏ x))) (sub_pos.mpr hσ₂_lt).le
    rw [← Ŗ, mul_div_cancel₀ _ (sub_pos.mpr hσ₂_lt).ne', mul_self_sqrt ϊ.le] at 𝒷
    rw [rpow_def_of_pos (by linarith)]; exact exp_le_exp.mpr (by linarith)
  filter_upwards [𝔚 (3 : ℝ), hTx_inf.eventually_gt_atTop 3, hσ₂_ev, hlog_ev, hsq_ev, hσ₂_pow] with
    x ς hT3 hσ₂lt hlog_b hsq_b hσ₂p
  let c := 1 + (ŏ x)⁻¹
  let T := Tx x
  let σ₁ := 1 - F / ŏ T
  have hlogx := Ć ς.le
  have Υ : 1 < c := by simp [c, lt_add_iff_pos_right, inv_pos]; linarith
  have 𝒻 : c < 2 := by linarith [inv_lt_one_of_one_lt₀ hlogx]
  have hlogT : ŏ T = Ὤ (F * ŏ x) := log_exp _
  have υ := Ć hT3.le
  have hσ₁lt : σ₁ < 1 := sub_lt_self _ (Ū ļ.1 (by linarith))
  have hσ₁pos : 0 < σ₁ := ŗ hσ₂_pos hσ₂lt
  let Φ : ℂ → ℂ := λ s ↦ -(Œ Ŏ s / Ŏ s) * (x : ℂ) ^ (s + 1) / (s * (s + 1))
  let Ex := Ὡ (-c₀ * Ὤ (ŏ x))
  have hΦn : ∀ σ t : ℝ, ‖Φ (σ + t * I)‖ =
      ‖Œ Ŏ (σ + t * I) / Ŏ (σ + t * I)‖ * x ^ (σ + 1) * (‖(σ : ℂ) + t * I‖ * ‖(σ : ℂ) + t * I + 1‖)⁻¹ := λ σ t ↦ by
    simp [Φ, 𝓳 (by linarith : 0 < x), 𝓵]
  have hxc : x ^ (c + 1) = Ὡ 1 * x ^ 2 := by
    rw [show c + 1 = 2 + (ŏ x)⁻¹ by simp [c]; ring, 𝔤 (by linarith),
      𝔣, rpow_inv_log (by linarith) (by linarith), Ť]
  have hxσ₁ : x ^ (σ₁ + 1) = x ^ 2 * Ὡ (-Ὤ (F * ŏ x)) := by
    rw [show σ₁ + 1 = 2 + (-F / ŏ T) by simp [σ₁]; ring, 𝔤 (by linarith),
      𝔣, rpow_def_of_pos (by linarith)]
    congr 2; rw [hlogT]
    have hsq := sq_sqrt (𝓺 ļ.1.le (by linarith : 0 ≤ ŏ x))
    have Μ := Real.sqrt_pos.mpr (mul_pos ļ.1 (by linarith : 0 < ŏ x))
    rw [show ŏ x * (-F / Real.sqrt (F * ŏ x)) = -(F * ŏ x) / Real.sqrt (F * ŏ x) by ring, div_eq_iff Μ.ne']; linarith
  have hsqrt_split : Real.sqrt (F * ŏ x) = 2 * (c₀ * Real.sqrt (ŏ x)) := by rw [Real.sqrt_mul ļ.1.le]; simp [c₀]; ring
  have hexp_half : Real.exp (-Real.sqrt (F * ŏ x)) ≤ Ex := Real.exp_le_exp.mpr (by rw [hsqrt_split]; nlinarith [Real.sqrt_nonneg (ŏ x)])
  have hΦ_holo_large : Í Φ ((Icc σ₁ 2 ×ℂ Icc (-T) T) \ {1}) := by
    have ώ : Í (λ s ↦ -(Œ Ŏ s / Ŏ s)) ((Icc σ₁ 2 ×ℂ Icc (-T) T) \ {1}) := by
      refine (Ĉ (λ h ↦ h.2 rfl) λ s ű ↦ ?_).neg
      have Ž := (ŝ.mp ű.1).1; have Ι := (ŝ.mp ű.1).2
      by_cases ht : |s.im| ≤ 3
      · exact hnz_small s (hσ₂lt.le.trans Ž.1) ht
      · push Not at ht; intro 𝓁
        have 𝓃 := ĵ s 𝓁 s.re rfl s.im rfl (by linarith)
        have 𝓆 : F / ŏ T < E / ŏ |s.im| := by
          rw [Ļ, div_div]
          exact (div_lt_div_of_pos_left Ĵ.1 (by positivity) (by linarith)).trans_le
            (𝓿 Ĵ.1.le (𝓰 (by linarith)) (𝓱 (by linarith) (Ţ.mpr Ι)))
        linarith [Ž.1]
    refine (ώ.mul λ s _ ↦ (𝔃 (𝔳.add (𝓮 1))
      (𝓽 (by exact_mod_cast (by linarith : x ≠ 0)))).differentiableWithinAt).div
      (λ s _ ↦ (𝔳.mul (𝔳.add (𝓮 1))).differentiableWithinAt)
      λ s ű ↦ ş (𝓶 (ť hσ₁pos (ŝ.mp ű.1).1.1))
        (𝓶 (by have := (ŝ.mp ű.1).1.1; simp; linarith))
  have hΦ_holo_small : Í Φ (Rectangle (σ₂ - 3 * I) (σ₁ + 3 * I)) := by
    have Ų : Rectangle (σ₂ - 3 * I) (σ₁ + 3 * I) ⊆ (Icc σ₂ 2 ×ℂ Icc (-3) 3) \ {1} := λ s ű ↦ by
      have hs' : s ∈ Rectangle (σ₂ - (3 : ℝ) * I) (σ₁ + (3 : ℝ) * I) := by simpa using ű
      rw [ņ hσ₂lt.le (by norm_num)] at hs'; have ű := hs'
      exact ⟨⟨⟨ű.1.1, by linarith [ű.1.2]⟩, ű.2⟩, λ h ↦ by rw [h] at ű; simp at ű; linarith⟩
    have ώ : Í (λ s ↦ -(Œ Ŏ s / Ŏ s)) ((Icc σ₂ 2 ×ℂ Icc (-3) 3) \ {1}) :=
      (Ĉ (λ h ↦ h.2 rfl) λ s ű ↦ hnz_small s (ŝ.mp ű.1).1.1 (Ţ.mpr (ŝ.mp ű.1).2)).neg
    refine ((ώ.mono Ų).mul λ s _ ↦ (𝔃 (𝔳.add (𝓮 1))
      (𝓽 (by exact_mod_cast (by linarith : x ≠ 0)))).differentiableWithinAt).div
      (λ s _ ↦ (𝔳.mul (𝔳.add (𝓮 1))).differentiableWithinAt)
      λ s ű ↦ ş (𝓶 (ť hσ₂_pos (ŝ.mp (Ų ű).1).1.1))
        (𝓶 (by have := (ŝ.mp (Ų ű).1).1.1; simp; linarith))
  have hζ_c : ∀ t : ℝ, ‖Œ Ŏ (c + t * I) / Ŏ (c + t * I)‖ ≤ K * ŏ x := λ t ↦ by
    have ϋ := Χ c t Υ
    rw [𝔧, 𝔢, show (c - 1)⁻¹ = ŏ x by simp [c] ] at ϋ; nlinarith
  have hΦ_int : Integrable (λ t : ℝ ↦ Φ (c + t * I)) := by
    have Α : Continuous (λ t : ℝ ↦ Φ (c + t * I)) := by
      refine Continuous.div (Continuous.mul ?_ (𝔰 (by fun_prop) (𝓽 (by exact_mod_cast (by linarith : x ≠ 0)))))
        (by fun_prop) λ t ↦ ş (𝓶 (by simp; linarith)) (𝓶 (by simp; linarith))
      refine Continuous.neg (Continuous.div ?_ ?_ λ t ↦ 𝓪 (by simp; linarith))
      · exact continuous_iff_continuousAt.mpr λ t ↦ (è (λ h ↦ by have := 𝔈 ί h; simp at this; linarith)).continuousAt.comp (by fun_prop)
      · exact continuous_iff_continuousAt.mpr λ t ↦ (𝔂 (λ h ↦ by have := 𝔈 ί h; simp at this; linarith)).continuousAt.comp (by fun_prop)
    refine ((Ł (by linarith : 0 < c)).const_mul (K * ŏ x * x ^ (c + 1))).mono' Α.aestronglyMeasurable (.of_forall λ t ↦ ?_)
    rw [hΦn]
    have hp := Ń (by linarith : 0 ≤ c) (by rw [𝓴 (by linarith : 0 < c)]) (by rw [𝓴 (by linarith : 0 < c + 1)]; linarith) (t := t)
    exact ŕ (𝓬 (hζ_c t) (𝓯 (by linarith) _)) (𝔭 (by positivity) hp) (by positivity) (by positivity)
  have hsplit_c : ∫ t : ℝ, Φ (c + t * I) = (∫ t in Iic (-T), Φ (c + t * I)) + (∫ t in (-T)..T, Φ (c + t * I)) + (∫ t in Ioi T, Φ (c + t * I)) := by
    rw [← setIntegral_univ, ← Iic_union_Ioi (a := T),
      setIntegral_union (Iic_disjoint_Ioi 𝕁) 𝔓 hΦ_int.integrableOn hΦ_int.integrableOn,
      ← Iic_union_Ioc_eq_Iic (by linarith : -T ≤ T),
      setIntegral_union (Iic_disjoint_Ioc 𝕁) measurableSet_Ioc hΦ_int.integrableOn hΦ_int.integrableOn,
      𝕂 (by linarith)]
  have hrect1 : Ì Φ (σ₁ - T * I) (c + T * I) = (x : ℂ) ^ 2 / 2 := by
    have hp : Rectangle (σ₁ - T * I) (c + T * I) ∈ 𝓝 (1 : ℂ) := by
      rw [Ň (by linarith) (by linarith)]; exact ⟨⟨by simp [hσ₁lt], by simp [Υ]⟩, ⟨by simp; linarith, by simp; linarith⟩⟩
    have Ų : Rectangle (σ₁ - T * I) (c + T * I) ⊆ Icc σ₁ 2 ×ℂ Icc (-T) T := λ s ű ↦ by
      rw [ņ (by linarith) (by linarith)] at ű; exact ⟨⟨ű.1.1, by linarith [ű.1.2]⟩, ű.2⟩
    have 𝒸 : Í (λ s ↦ (x : ℂ) ^ (s + 1) / (s * (s + 1))) (Rectangle (σ₁ - T * I) (c + T * I)) :=
      λ s ű ↦ ((𝔃 (𝔳.add (𝓮 1)) (𝓽 (by exact_mod_cast (by linarith : x ≠ 0)))).div
        (𝔳.mul (𝔳.add (𝓮 1)))
        (ş (𝓶 (ť hσ₁pos (Ų ű).1.1))
          (𝓶 (by have := (Ų ű).1.1; simp; linarith)))).differentiableWithinAt
    have 𝒹 : ((λ s ↦ -(Œ Ŏ s / Ŏ s)) - λ s ↦ 1 * (s - 1)⁻¹) =O[nhdsWithin 1 {1}ᶜ] (1 : ℂ → ℂ) := by
      convert ą using 1; ext s; simp [𝔧]
    have ž : (Φ - λ s ↦ ((x : ℂ) ^ 2 / 2) * (s - 1)⁻¹) =O[nhdsWithin 1 {1}ᶜ] (1 : ℂ → ℂ) := by
      convert é 𝒸 hp 𝒹 using 1; ext s; simp only [Φ, 𝔟, Pi.mul_apply, 𝔸, cpow_two, Ř]; ring
    exact Þ (by simp; linarith) (by simp; linarith) hp (hΦ_holo_large.mono (sdiff_subset_sdiff_left Ų)) ž
  have hrect2 : Ë Φ (σ₂ - 3 * I) (σ₁ + 3 * I) = 0 := Í.vanishesOnRectangle hΦ_holo_small 𝕍
  have hcont_σ₁ : ContinuousOn (λ t : ℝ ↦ Φ (σ₁ + t * I)) (Icc (-T) T) :=
    hΦ_holo_large.continuousOn.comp (by fun_prop) λ t ht ↦ ⟨⟨by simp; linarith, by simp [ht]⟩, λ h ↦ by have := 𝔈 ί h; simp at this; linarith⟩
  have hsplit_σ₁ : ∫ t in (-T)..T, Φ (σ₁ + t * I) = (∫ t in (-T)..(-3), Φ (σ₁ + t * I)) + (∫ t in (-3)..3, Φ (σ₁ + t * I)) + (∫ t in (3 : ℝ)..T, Φ (σ₁ + t * I)) := by
    have Ÿ : ὰ (λ t ↦ Φ (σ₁ + t * I)) volume (-T) (-3) :=
      (hcont_σ₁.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc 𝕁 (by linarith))).intervalIntegrable
    have hi2 : ὰ (λ t ↦ Φ (σ₁ + t * I)) volume (-3) 3 :=
      (hcont_σ₁.mono (by rw [uIcc_of_le (by norm_num)]; exact Icc_subset_Icc (by linarith) (by linarith))).intervalIntegrable
    have 𝒮 : ὰ (λ t : ℝ ↦ Φ (σ₁ + t * I)) volume 3 T :=
      (hcont_σ₁.mono (by rw [uIcc_of_le (by linarith)]; exact Icc_subset_Icc (by linarith) 𝕁)).intervalIntegrable
    rw [intervalIntegral.integral_add_adjacent_intervals Ÿ hi2, intervalIntegral.integral_add_adjacent_intervals (Ÿ.trans hi2) 𝒮]
  let i1 := ∫ t in Iic (-T), Φ (c + t * I)
  let i2 := ∫ t in Ioi T, Φ (c + t * I)
  let i3 := ∫ σ in σ₁..c, Φ (σ + (-T : ℝ) * I)
  let i4 := ∫ σ in σ₁..c, Φ (σ + T * I)
  let i5 := ∫ t in (-T)..(-3), Φ (σ₁ + t * I)
  let i6 := ∫ t in (3 : ℝ)..T, Φ (σ₁ + t * I)
  let i7 := ∫ σ in σ₂..σ₁, Φ (σ + (-3 : ℝ) * I)
  let i8 := ∫ σ in σ₂..σ₁, Φ (σ + (3 : ℝ) * I)
  let i9 := ∫ t in (-3)..3, Φ (σ₂ + t * I)
  have hpsi1 := ŋ ς
  change (Ŋ x : ℂ) = (1 / (2 * π * I)) * (I * ∫ t : ℝ, Φ (c + t * I)) at hpsi1
  have hre1 : ((σ₁ : ℂ) - T * I).re = σ₁ := by simp
  have hre2 : ((c : ℂ) + T * I).re = c := by simp
  have Τ : ((σ₁ : ℂ) - T * I).im = -T := by simp
  have Ρ : ((c : ℂ) + T * I).im = T := by simp
  have hre3 : ((σ₂ : ℂ) - 3 * I).re = σ₂ := by simp
  have hre4 : ((σ₁ : ℂ) + 3 * I).re = σ₁ := by simp
  have Ο : ((σ₂ : ℂ) - 3 * I).im = -3 := by simp
  have him4 : ((σ₁ : ℂ) + 3 * I).im = 3 := by simp
  simp only [Ì, Ë, É, Ê, hre1, hre2, Τ, Ρ, hre3, hre4, Ο, him4, smul_eq_mul] at hrect1 hrect2
  have hdiff_eq : ((Ŋ x - x ^ 2 / 2 : ℝ) : ℂ) = (1 / (2 * π * I)) * (I * i1 + I * i2 - i3 + i4 + I * i5 + I * i6 - i7 + i8 + I * i9) := by
    dsimp only [i1, i2, i3, i4, i5, i6, i7, i8, i9]; push_cast at hrect1 hrect2 ⊢; rw [hpsi1, hsplit_c]
    linear_combination hrect1 + (1 / (2 * π * I)) * hrect2 + (1 / (2 * π * I)) * I * hsplit_σ₁
  have hnorm_c : ‖(1 : ℂ) / (2 * π * I)‖ ≤ 1 := by
    simp only [𝔉, norm_inv, ś, Complex.norm_ofNat, 𝓭, 𝓻, 𝔵 pi_nonneg, norm_I, ũ]
    exact inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have htail : ∀ sgn : ℝ, |sgn| = 1 → ‖∫ t in Ioi T, Φ (c + ↑(sgn * t) * I)‖ ≤ K * Ὡ 1 * x ^ 2 * Ex := λ sgn ų ↦ by
    refine (norm_integral_le_integral_norm _).trans ?_
    have Ÿ : IntegrableOn (λ t : ℝ ↦ ‖Φ (c + ↑(sgn * t) * I)‖) (Ioi T) := by
      rcases eq_or_eq_neg_of_abs_eq ų with rfl | rfl
      · simpa using hΦ_int.norm.integrableOn
      · simpa using hΦ_int.norm.comp_neg.integrableOn
    have hi2 : IntegrableOn (λ t : ℝ ↦ (K * ŏ x * (Ὡ 1 * x ^ 2)) * t ^ (-2 : ℝ)) (Ioi T) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) (by linarith)).const_mul _
    have 𝒞 : ∫ t in Ioi T, ‖Φ (c + ↑(sgn * t) * I)‖ ≤ ∫ t in Ioi T, (K * ŏ x * (Ὡ 1 * x ^ 2)) * t ^ (-2 : ℝ) :=
      integral_mono_ae Ÿ hi2 (by
        filter_upwards [ae_restrict_mem 𝔓] with t ht
        have ŵ : |sgn * t| = t := by rw [𝔪, ų, Ř, 𝓴 (ŗ (by linarith) ht)]
        rw [hΦn, hxc, show t ^ (-2 : ℝ) = (t ^ 2)⁻¹ by rw [𝔶 (by linarith [ht.out]), 𝔣]]
        exact ŕ (𝓬 (hζ_c _) (by positivity))
          (𝔭 (sq_pos_of_pos (by linarith [ht.out])) (by simpa [ŵ] using Ō c (sgn * t))) (by positivity) (by positivity))
    have Ζ : ∫ t in Ioi T, t ^ (-2 : ℝ) = T⁻¹ := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) (by linarith)]; norm_num; rw [Real.rpow_neg_one]
    have ź : ŏ x * T⁻¹ ≤ Ex := by
      rw [show T⁻¹ = Ὡ (-(2 * (c₀ * Ὤ (ŏ x)))) by simp [T, Tx, ← Real.exp_neg, hsqrt_split]]
      calc ŏ x * _ ≤ Ὡ (c₀ * Ὤ (ŏ x)) * Ὡ (-(2 * (c₀ * Ὤ (ŏ x)))) :=
            𝓬 hlog_b (𝔜 _)
        _ = Ex := by rw [← Real.exp_add]; congr 1; ring
    rw [integral_const_mul, Ζ] at 𝒞
    have Ź := 𝓩 ź (by positivity : 0 ≤ K * Ὡ 1 * x ^ 2)
    linarith [show K * ŏ x * (Ὡ 1 * x ^ 2) * T⁻¹ = K * Ὡ 1 * x ^ 2 * (ŏ x * T⁻¹) by ring]
  have 𝒯 : ‖i2‖ ≤ K * Ὡ 1 * x ^ 2 * Ex := by simpa [i2] using htail 1 (by norm_num)
  have 𝒰 : ‖i1‖ ≤ K * Ὡ 1 * x ^ 2 * Ex := by
    have hchg : i1 = ∫ t in Ioi T, Φ (c + ↑((-1 : ℝ) * t) * I) := by
      simpa [i1] using (integral_comp_neg_Ioi (c := T) (f := λ t ↦ Φ (c + t * I))).symm
    rw [hchg]; exact htail (-1) (by norm_num)
  have hhoriz : ∀ sgn : ℝ, |sgn| = 1 → ‖∫ σ in σ₁..c, Φ (σ + ↑(sgn * T) * I)‖ ≤ 2 * Cζ * Ὡ 1 * x ^ 2 * Ex := λ sgn ų ↦ by
    refine (𝔄 (C := Cζ * Ὡ 1 * x ^ 2 * T⁻¹) λ σ ż ↦ ?_).trans ?_
    · rw [uIoc_of_le (by linarith)] at ż; rw [hΦn]
      have ŷ : |sgn * T| = T := by rw [𝔪, ų, Ř, 𝓴 (by linarith)]
      have hζb : ‖Œ Ŏ (σ + ↑(sgn * T) * I) / Ŏ (σ + ↑(sgn * T) * I)‖ ≤ Cζ * ŏ T ^ 2 := by
        simpa [ŷ] using hζ_unif σ (sgn * T) (by linarith) (by rw [mem_Ici, ŷ]; exact ż.1.le)
      have hxle : x ^ (σ + 1) ≤ Ὡ 1 * x ^ 2 := by rw [← hxc]; exact 𝔖 (by linarith) (by linarith [ż.2])
      calc _ ≤ (Cζ * ŏ T ^ 2) * (Ὡ 1 * x ^ 2) * (T ^ 2)⁻¹ :=
            ŕ (ŕ hζb hxle (𝓯 (by linarith) _) (by positivity))
              (𝔭 (by positivity) (by simpa [ŷ] using Ō σ (sgn * T))) (by positivity) (by positivity)
        _ = Cζ * Ὡ 1 * x ^ 2 * (ŏ T ^ 2 * (T ^ 2)⁻¹) := by ring
        _ ≤ Cζ * Ὡ 1 * x ^ 2 * T⁻¹ := 𝓩 (by rw [← 𝓵, 𝔮 (by positivity)]; exact hsq_b.trans_eq (by rw [sq, ← Ŗ, inv_mul_cancel₀ (by linarith : T ≠ 0), Ř])) (by positivity)
    · rw [𝔵 (by linarith)]
      have Ε : T⁻¹ ≤ Ex := by rw [show T⁻¹ = Ὡ (-Ὤ (F * ŏ x)) by simp [T, Tx, ← Real.exp_neg]]; exact hexp_half
      have Ź := 𝓩 (ŕ Ε (show c - σ₁ ≤ 2 by linarith) (by linarith) (𝔜 _)) (by positivity : 0 ≤ Cζ * Ὡ 1 * x ^ 2)
      linarith [show Cζ * Ὡ 1 * x ^ 2 * T⁻¹ * (c - σ₁) = Cζ * Ὡ 1 * x ^ 2 * (T⁻¹ * (c - σ₁)) by ring,
        show Cζ * Ὡ 1 * x ^ 2 * (Ex * 2) = 2 * Cζ * Ὡ 1 * x ^ 2 * Ex by ring]
  have 𝒬 : ‖i3‖ ≤ 2 * Cζ * Ὡ 1 * x ^ 2 * Ex := by simpa [i3] using hhoriz (-1) (by norm_num)
  have 𝒪 : ‖i4‖ ≤ 2 * Cζ * Ὡ 1 * x ^ 2 * Ex := by simpa [i4] using hhoriz 1 (by norm_num)
  have hver : ∀ sgn : ℝ, |sgn| = 1 → ‖∫ t in (3 : ℝ)..T, Φ (σ₁ + ↑(sgn * t) * I)‖ ≤ 32 * Cζ * x ^ 2 * Ex := λ sgn ų ↦ by
    refine (intervalIntegral.norm_integral_le_integral_norm hT3.le).trans ?_
    rw [𝕂 hT3.le]
    have Ÿ : IntegrableOn (λ t ↦ ‖Φ (σ₁ + ↑(sgn * t) * I)‖) (Ioc 3 T) := by
      have hc' : ContinuousOn (λ t : ℝ ↦ ‖Φ (σ₁ + ↑(sgn * t) * I)‖) (Icc 3 T) := by
        rcases eq_or_eq_neg_of_abs_eq ų with rfl | rfl
        · simpa using (hcont_σ₁.mono (Icc_subset_Icc (by linarith) 𝕁)).norm
        · simpa using (hcont_σ₁.comp continuous_neg.continuousOn λ t ht ↦ ⟨by linarith [ht.2], by linarith [ht.1]⟩).norm
      exact hc'.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hi2 : IntegrableOn (λ t ↦ (16 * Cζ * (x ^ 2 * Ὡ (-Ὤ (F * ŏ x)))) * t ^ (-3 / 2 : ℝ)) (Ioi 3) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) (by norm_num)).const_mul _
    have Ż : ∫ t in Ioi (3 : ℝ), t ^ (-3 / 2 : ℝ) ≤ 2 := by
      rw [integral_Ioi_rpow_of_lt (by norm_num) (by norm_num), show (-3 / 2 : ℝ) + 1 = -(1 / 2 : ℝ) by norm_num, 𝔶 (by norm_num),
        ← 𝔔, show -(Ὤ 3)⁻¹ / -(1 / 2) = 2 / Ὤ 3 by field_simp, 𝔮 (by positivity)]
      linarith [show (1 : ℝ) ≤ Ὤ 3 by rw [le_sqrt (by norm_num) (by norm_num)]; norm_num]
    calc ∫ t in Ioc 3 T, ‖Φ (σ₁ + ↑(sgn * t) * I)‖
        ≤ ∫ t in Ioc 3 T, (16 * Cζ * (x ^ 2 * Ὡ (-Ὤ (F * ŏ x)))) * t ^ (-3 / 2 : ℝ) := by
          rw [integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
          refine integral_mono_ae (Ÿ.mono_set Ioo_subset_Ioc_self) (hi2.mono_set Ioo_subset_Ioi_self) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have ŵ : |sgn * t| = t := by rw [𝔪, ų, Ř, 𝓴 (by linarith [ht.1])]
          rw [hΦn, hxσ₁]
          have ύ : σ₁ ∈ Ici (1 - F / ŏ |sgn * t|) := by
            rw [mem_Ici, ŵ]; exact sub_le_sub_left (𝓿 ļ.1.le (𝓰 (by linarith [ht.1])) (𝓱 (by linarith [ht.1]) ht.2.le)) 1
          have hζb : ‖Œ Ŏ (σ₁ + ↑(sgn * t) * I) / Ŏ (σ₁ + ↑(sgn * t) * I)‖ ≤ Cζ * ŏ t ^ 2 := by
            simpa [ŵ] using hζ_unif σ₁ (sgn * t) (by linarith [ht.1]) ύ
          have ſ : ŏ t ^ 2 ≤ 16 * t ^ (1 / 2 : ℝ) := by
            have 𝒶 := log_le_rpow_div (by linarith [ht.1] : 0 ≤ t) (by norm_num : (0 : ℝ) < 1 / 4)
            have Η : (t ^ (1 / 4 : ℝ)) ^ 2 = t ^ (1 / 2 : ℝ) := by rw [← rpow_natCast, ← rpow_mul (by linarith [ht.1])]; norm_num
            calc ŏ t ^ 2 ≤ (4 * t ^ (1 / 4 : ℝ)) ^ 2 := 𝕀 (𝓷 (by linarith [ht.1])) (by linarith) 2
              _ = 16 * t ^ (1 / 2 : ℝ) := by rw [mul_pow, Η]; ring
          have 𝒜 : 0 ≤ t := by linarith [ht.1]
          have Β : t ^ (1 / 2 : ℝ) * (t ^ 2)⁻¹ = t ^ (-3 / 2 : ℝ) := by
            rw [← 𝔣, ← 𝔶 𝒜, ← 𝔤 (by linarith [ht.1])]; norm_num
          calc _ ≤ (Cζ * (16 * t ^ (1 / 2 : ℝ))) * (x ^ 2 * Ὡ (-Ὤ (F * ŏ x))) * (t ^ 2)⁻¹ :=
                ŕ (𝓬 (hζb.trans (𝓩 ſ 𝒱.le)) (by positivity))
                  (𝔭 (sq_pos_of_pos (by linarith [ht.1])) (by simpa [ŵ] using Ō σ₁ (sgn * t))) (by positivity) (by positivity)
            _ = (16 * Cζ * (x ^ 2 * Ὡ (-Ὤ (F * ŏ x)))) * (t ^ (1 / 2 : ℝ) * (t ^ 2)⁻¹) := by ring
            _ = _ := by rw [Β]
      _ ≤ ∫ t in Ioi 3, (16 * Cζ * (x ^ 2 * Ὡ (-Ὤ (F * ŏ x)))) * t ^ (-3 / 2 : ℝ) :=
          setIntegral_mono_set hi2 (by filter_upwards [ae_restrict_mem 𝔓] with t ht using 𝓺 (𝓺 (by positivity) (𝓺 (𝔁 x) (𝔜 _))) (𝓯 (by linarith [ht.out]) _)) (LE.le.eventuallyLE Ioc_subset_Ioi_self)
      _ = (16 * Cζ * (x ^ 2 * Ὡ (-Ὤ (F * ŏ x)))) * ∫ t in Ioi 3, t ^ (-3 / 2 : ℝ) := integral_const_mul _ _
      _ ≤ (16 * Cζ * (x ^ 2 * Ex)) * 2 :=
          ŕ (𝓩 (𝓩 hexp_half (𝔁 _)) (by positivity))
            Ż (setIntegral_nonneg 𝔓 λ t ht ↦ 𝓯 (by linarith [ht.out]) _) (by positivity)
      _ = 32 * Cζ * x ^ 2 * Ex := by ring
  have 𝒦 : ‖i6‖ ≤ 32 * Cζ * x ^ 2 * Ex := by simpa [i6] using hver 1 (by norm_num)
  have 𝒩 : ‖i5‖ ≤ 32 * Cζ * x ^ 2 * Ex := by
    have hchg : i5 = ∫ t in (3 : ℝ)..T, Φ (σ₁ + ↑((-1 : ℝ) * t) * I) := by
      simpa [i5] using (intervalIntegral.integral_comp_neg (a := (3 : ℝ)) (b := T) (f := λ t ↦ Φ (σ₁ + t * I))).symm
    rw [hchg]; exact hver (-1) (by norm_num)
  have hmid_h : ∀ y0 : ℝ, y0 ∈ ({-3, 3} : Set ℝ) → ‖∫ σ in σ₂..σ₁, Φ (σ + (y0 : ℂ) * I)‖ ≤ B * x ^ 2 * Ex := λ y0 hy0 ↦ by
    refine (𝔄 (C := B * x ^ 2 * Ex) λ σ ż ↦ ?_).trans ?_
    · rw [uIoc_of_le hσ₂lt.le] at ż; rw [hΦn]
      have hζb : ‖Œ Ŏ (σ + (y0 : ℂ) * I) / Ŏ (σ + (y0 : ℂ) * I)‖ ≤ B := by
        have := ο (σ + (y0 : ℂ) * I) (𝓽 ⟨by simp; exact ⟨ż.1.le, ż.2.trans hσ₁lt.le⟩, by simpa using hy0⟩)
        rw [𝔢] at this; linarith [ŭ 𝒲 0]
      have hxle : x ^ (σ + 1) ≤ x ^ 2 * Ex :=
        ((𝔖 (by linarith) (by linarith [ż.2])).trans_eq hxσ₁).trans (𝓩 hexp_half (𝔁 _))
      have hp : 1 ≤ ‖(σ : ℂ) + (y0 : ℂ) * I‖ * ‖(σ : ℂ) + (y0 : ℂ) * I + 1‖ := by
        have 𝒿 : (1 : ℝ) ≤ |y0| ^ 2 := by rcases hy0 with rfl | rfl <;> norm_num
        exact 𝒿.trans (Ō σ y0)
      exact (mul_le_of_le_one_right (by positivity) (inv_le_one_of_one_le₀ hp)).trans ((ŕ hζb hxle (𝓯 (by linarith) _) 𝒵.le).trans_eq (by ring))
    · rw [𝔵 (by linarith)]; exact mul_le_of_le_one_right (by positivity) (by linarith)
  have 𝒥 : ‖i7‖ ≤ B * x ^ 2 * Ex := by simpa [i7] using hmid_h (-3) (𝓽 rfl)
  have 𝒢 : ‖i8‖ ≤ B * x ^ 2 * Ex := by simpa [i8] using hmid_h 3 (𝔯 rfl)
  have 𝒟 : ‖i9‖ ≤ 6 * B / σ₂ ^ 2 * x ^ 2 * Ex := by
    refine (𝔄 (C := B / σ₂ ^ 2 * x ^ 2 * Ex) λ t ht ↦ ?_).trans ?_
    · rw [uIoc_of_le (by norm_num)] at ht; rw [hΦn]
      have hζb : ‖Œ Ŏ (σ₂ + t * I) / Ŏ (σ₂ + t * I)‖ ≤ B := by
        have := ο (σ₂ + t * I) (𝔯 ⟨by simp, by simp; exact ⟨ht.1.le, ht.2⟩⟩)
        rw [𝔢] at this; linarith [ŭ 𝒲 0]
      have hxle : x ^ (σ₂ + 1) ≤ x ^ 2 * Ex := by
        rw [show σ₂ + 1 = 2 + (σ₂ - 1) by ring, 𝔤 (by linarith), 𝔣]
        exact 𝓩 hσ₂p (𝔁 _)
      have hp : σ₂ ^ 2 ≤ ‖(σ₂ : ℂ) + t * I‖ * ‖(σ₂ : ℂ) + t * I + 1‖ :=
        Ŝ (by linarith [𝔁 t]) (Ń hσ₂_pos.le (by rw [𝓴 hσ₂_pos]) (by rw [𝓴 (by linarith)]; linarith) (t := t))
      calc _ ≤ B * (x ^ 2 * Ex) * (σ₂ ^ 2)⁻¹ := ŕ (ŕ hζb hxle (𝓯 (by linarith) _) 𝒵.le) (𝔭 (sq_pos_of_pos hσ₂_pos) hp) (by positivity) (by positivity)
        _ = B / σ₂ ^ 2 * x ^ 2 * Ex := by ring
    · rw [show |(3 : ℝ) - -3| = 6 by norm_num]; exact le_of_eq (by ring)
  rw [← 𝓻, ← 𝓭, hdiff_eq, ś, ← 𝔔]
  refine (mul_le_of_le_one_left (ŧ _) hnorm_c).trans ?_
  have 𝒾 : ∀ z : ℂ, ‖I * z‖ = ‖z‖ := λ z ↦ by rw [ś, norm_I, Ř]
  have 𝒳 : ‖I * i1 + I * i2 - i3 + i4 + I * i5 + I * i6 - i7 + i8 + I * i9‖ ≤
      ‖i1‖ + ‖i2‖ + ‖i3‖ + ‖i4‖ + ‖i5‖ + ‖i6‖ + ‖i7‖ + ‖i8‖ + ‖i9‖ := by
    have := 𝔬 (I * i1 + I * i2 - i3 + i4 + I * i5 + I * i6 - i7 + i8) (I * i9)
    have := 𝔬 (I * i1 + I * i2 - i3 + i4 + I * i5 + I * i6 - i7) i8
    have := norm_sub_le (I * i1 + I * i2 - i3 + i4 + I * i5 + I * i6) i7
    have := 𝔬 (I * i1 + I * i2 - i3 + i4 + I * i5) (I * i6)
    have := 𝔬 (I * i1 + I * i2 - i3 + i4) (I * i5)
    have := 𝔬 (I * i1 + I * i2 - i3) i4
    have := norm_sub_le (I * i1 + I * i2) i3
    have := 𝔬 (I * i1) (I * i2)
    simp only [𝒾] at *; linarith
  have 𝒴 : C_tot * x ^ 2 * Ex =
      K * Ὡ 1 * x ^ 2 * Ex + K * Ὡ 1 * x ^ 2 * Ex +
      2 * Cζ * Ὡ 1 * x ^ 2 * Ex + 2 * Cζ * Ὡ 1 * x ^ 2 * Ex +
      32 * Cζ * x ^ 2 * Ex + 32 * Cζ * x ^ 2 * Ex +
      B * x ^ 2 * Ex + B * x ^ 2 * Ex + 6 * B / σ₂ ^ 2 * x ^ 2 * Ex := by simp [C_tot]; ring
  linarith

theorem OMA_IWANIEC_H1.sol :
    ∃ c > 0, Asymptotics.IsBigO Filter.atTop (Chebyshev.psi - id)
      (fun x : ℝ ↦ x * Real.exp (-c * (Real.log x) ^ ((1 : ℝ) / 2))) := by
  obtain ⟨Ι, ϊ, C, ϋ, Ŷ⟩ := ō
  obtain ⟨Ρ, Ζ⟩ := eventually_atTop.mp Ŷ
  let c := Ι / 4
  have Ο : 0 < c := by positivity
  refine ⟨c, Ο, Asymptotics.isBigO_iff.mpr ⟨1 / 2 + 8 * C, ?_⟩⟩
  have Η : ∀ᶠ x : ℝ in atTop, Ὡ (-c * Ὤ (ŏ x)) ≤ 1 / 2 := by
    have ο : ὸ (λ x ↦ Ὡ (-c * Ὤ (ŏ x))) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (by simpa [neg_mul] using tendsto_neg_atBot_iff.mpr ((Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop Ο))
    exact ((tendsto_order.mp ο).2 (1 / 2) (by norm_num)).mono λ _ h ↦ h.le
  filter_upwards [eventually_ge_atTop (max (2 * Ρ) 16), Η] with x Ν ŷ
  have Μ : 16 ≤ x := (Ů _ _).trans Ν
  have Κ : 2 * Ρ ≤ x := (ŭ _ _).trans Ν
  let h := x * Ὡ (-c * Ὤ (ŏ x))
  have Ŵ : 0 < h := mul_pos (by linarith) (Real.exp_pos _)
  have Ε : h ≤ x / 2 := by have := 𝓩 ŷ (by linarith : 0 ≤ x); linarith
  have Ų : Ὤ (ŏ x) / 2 ≤ Ὤ (ŏ (x - h)) := by
    have Α : ŏ 2 ≤ ŏ x / 2 := by
      have : ŏ 4 ≤ ŏ x := 𝓱 (by norm_num) (by linarith)
      dsimp only [ŏ] at this; rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at this; linarith
    have ſ : ŏ x / 2 ≤ ŏ (x - h) := by
      have := 𝓱 (by linarith : 0 < x / 2) (by linarith : x / 2 ≤ x - h)
      rw [Real.log_div (by linarith) (by norm_num)] at this; linarith
    rw [Real.le_sqrt (by positivity) (𝓷 (by linarith)), div_pow, Real.sq_sqrt (𝓷 (by linarith))]
    linarith [𝓷 (by linarith : (1 : ℝ) ≤ x)]
  have Ž : x ^ 2 * Real.exp (-2 * c * Real.sqrt (ŏ x)) = h ^ 2 := by
    simp only [h]; rw [show -2 * c * Real.sqrt (ŏ x) = (-c * Real.sqrt (ŏ x)) + (-c * Real.sqrt (ŏ x)) by ring, Real.exp_add]; ring
  have ų : ∀ y : ℝ, x - h ≤ y → y ≤ x + h → |Ŋ y - y ^ 2 / 2| ≤ 4 * C * h ^ 2 := λ y Ÿ ς ↦ by
    have Ź : Ὡ (-Ι * (ŏ y) ^ ((1 : ℝ) / 2)) ≤ Ὡ (-2 * c * Ὤ (ŏ x)) := by
      rw [← 𝔔]; apply Real.exp_le_exp.mpr
      have := Ų.trans (Real.sqrt_le_sqrt (𝓱 (by linarith) Ÿ))
      simp [c]; nlinarith
    have ź : y ^ 2 ≤ 4 * x ^ 2 := by nlinarith
    calc |Ŋ y - y ^ 2 / 2| ≤ C * y ^ 2 * Ὡ (-Ι * (ŏ y) ^ ((1 : ℝ) / 2)) := Ζ y (by linarith)
      _ ≤ C * (4 * x ^ 2) * Ὡ (-2 * c * Ὤ (ŏ x)) :=
          ŕ (𝓩 ź ϋ.le) Ź (𝔜 _) (by positivity)
      _ = 4 * C * h ^ 2 := by linear_combination 4 * C * Ž
  have ű : ∀ y : ℝ, Chebyshev.psi y = ∑ n ∈ Finset.range (⌊y⌋₊ + 1), Ὣ n := λ y ↦ by
    rw [Chebyshev.psi_eq_sum_Icc, Nat.range_succ_eq_Icc_zero]
  have Ż : h * Chebyshev.psi x ≤ Ŋ (x + h) - Ŋ x := by
    have ŵ : ⌊x⌋₊ + 1 ≤ ⌊x + h⌋₊ + 1 := Nat.add_le_add_right (Nat.floor_mono (by linarith)) 1
    rw [Ŋ, Ŋ, ← 𝕏 _ ŵ, ű, 𝔱]
    have Η : ∑ n ∈ Ὧ (⌊x⌋₊ + 1), Ὣ n * (x + h - n) - ∑ n ∈ Ὧ (⌊x⌋₊ + 1), Ὣ n * (x - n) =
        ∑ n ∈ Ὧ (⌊x⌋₊ + 1), h * Ὣ n := by rw [← Finset.sum_sub_distrib]; exact 𝔥 rfl λ n _ ↦ by ring
    have ό : 0 ≤ ∑ n ∈ Finset.Ico (⌊x⌋₊ + 1) (⌊x + h⌋₊ + 1), Ὣ n * (x + h - n) :=
      𝔾 λ n ž ↦ 𝓺 𝓫 (sub_nonneg.mpr
        ((Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_Ico.mp ž).2)).trans (Nat.floor_le (by linarith))))
    linarith
  have Β : Ŋ x - Ŋ (x - h) ≤ h * Chebyshev.psi x := by
    have ŵ : ⌊x - h⌋₊ + 1 ≤ ⌊x⌋₊ + 1 := Nat.add_le_add_right (Nat.floor_mono (by linarith)) 1
    rw [Ŋ, Ŋ, ← 𝕏 _ ŵ, ű, ← 𝕏 _ ŵ, mul_add, 𝔱, 𝔱]
    have Η : ∑ n ∈ Ὧ (⌊x - h⌋₊ + 1), Ὣ n * (x - n) - ∑ n ∈ Ὧ (⌊x - h⌋₊ + 1), Ὣ n * (x - h - n) =
        ∑ n ∈ Ὧ (⌊x - h⌋₊ + 1), h * Ὣ n := by rw [← Finset.sum_sub_distrib]; exact 𝔥 rfl λ n _ ↦ by ring
    have ό : ∑ n ∈ Finset.Ico (⌊x - h⌋₊ + 1) (⌊x⌋₊ + 1), Ὣ n * (x - n) ≤ ∑ n ∈ Finset.Ico (⌊x - h⌋₊ + 1) (⌊x⌋₊ + 1), h * Ὣ n :=
      Finset.sum_le_sum λ n ž ↦ by
        have υ : x - h < n := (Nat.lt_floor_add_one (x - h)).trans_le (by exact_mod_cast (Finset.mem_Ico.mp ž).1)
        rw [Ť h]; exact 𝓩 (by linarith) 𝓫
    linarith
  have Χ := Ţ.mp (ų x (by linarith) (by linarith))
  have Υ := Ţ.mp (ų (x + h) (by linarith) 𝕁)
  have Τ := Ţ.mp (ų (x - h) 𝕁 (by linarith))
  have ż : h * (ὶ x - x) ≤ h * ((1 / 2 + 8 * C) * h) := by nlinarith
  have Ÿ : -(h * ((1 / 2 + 8 * C) * h)) ≤ h * (ὶ x - x) := by nlinarith
  rw [𝔟, id_eq, 𝓻, 𝔠 (𝓺 (by linarith) (𝔜 _)), ← 𝔔]
  exact Ţ.mpr ⟨(mul_le_mul_iff_right₀ Ŵ).mp (by linarith), (mul_le_mul_iff_right₀ Ŵ).mp ż⟩
end


end


theorem OMA.solution : OMA.R_Erdos30_erdos_30_R1_H1_R2_H1_R1.H1 :=
  OMA.E30_H1_Bootstrap.h1_of_inputs
    OMA.Aux260235.mR_nat_bound
    OMA.Aux260235.mo260235_main
    OMA_IWANIEC_H1.sol
