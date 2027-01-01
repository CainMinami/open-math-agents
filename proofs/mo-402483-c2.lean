import OMAStatements.S_mo_402483_c2
import Mathlib

namespace MO402483c2
open Set InnerProductSpace OMA.S_mo_402483_c2 Filter Topology Metric

lemma fderiv_sq : fderiv ℝ (fun x : ℂ => ‖x‖ ^ 2) = fun x => (2 : ℝ) • innerSL ℝ x := by
  funext x
  rw [(hasStrictFDerivAt_norm_sq x).hasFDerivAt.fderiv, ofNat_smul_eq_nsmul ℝ]

lemma fderiv2_sq (p e : ℂ) :
    fderiv ℝ (fderiv ℝ fun x : ℂ => ‖x‖ ^ 2) p e e = 2 * ‖e‖ ^ 2 := by
  have h2 : HasFDerivAt (fun x : ℂ => (2 : ℝ) • innerSL ℝ x) ((2 : ℝ) • (innerSL ℝ : ℂ →L[ℝ] _)) p :=
    HasFDerivAt.fun_const_smul ((innerSL ℝ : ℂ →L[ℝ] _).hasFDerivAt) 2
  rw [fderiv_sq, h2.fderiv]
  change (2 : ℝ) * inner ℝ e e = _
  rw [real_inner_self_eq_norm_sq]

lemma lap_sq (p : ℂ) : Laplacian.laplacian (fun x : ℂ => ‖x‖ ^ 2) p = 4 := by
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply]
  have h1 := fderiv2_sq p 1
  have h2 := fderiv2_sq p Complex.I
  simp only [norm_one, Complex.norm_I] at h1 h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h1, h2]; norm_num

/-- On a small ball every pure second derivative of `u` is the real part of an analytic function. -/
lemma second_re {U : Set ℂ} {u : ℂ → ℝ} {c : ℝ} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hc : ∀ z ∈ U, Laplacian.laplacian u z = c) {z₀ : ℂ} {r : ℝ} (hr : ball z₀ r ⊆ U) (e : ℂ) :
    ∃ G : ℂ → ℂ, AnalyticOnNhd ℂ G (ball z₀ r) ∧ ∀ z ∈ ball z₀ r, hess u z e e = (G z).re := by
  set q : ℂ → ℝ := fun x => ‖x‖ ^ 2 with hq
  have cq : ∀ z, ContDiffAt ℝ 2 q z := fun z => (contDiff_norm_sq ℝ).contDiffAt
  have cu : ∀ z ∈ U, ContDiffAt ℝ 2 u z := fun z hz => hu.contDiffAt (hU.mem_nhds hz)
  have cs : ∀ z, ContDiffAt ℝ 2 ((-(c / 4)) • q) z := fun z =>
    contDiffAt_const.mul (cq z)
  have hh : HarmonicOnNhd (u + (-(c / 4)) • q) (ball z₀ r) := by
    intro z hz
    refine ⟨(cu z (hr hz)).add (cs z), ?_⟩
    filter_upwards [hU.mem_nhds (hr hz)] with w hw
    rw [(cu w hw).laplacian_add (cs w), laplacian_smul _ (cq w), hc w hw, lap_sq]
    simp
  obtain ⟨F, hF, hFu⟩ := hh.exists_analyticOnNhd_ball_re_eq
  have hu' : ∀ z ∈ ball z₀ r, u z = (c / 4) * q z + (F z).re := by
    intro z hz
    have := hFu hz
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    rw [this]; ring
  have d1 : ∀ z ∈ ball z₀ r, fderiv ℝ u z e = (c / 4) * (2 * inner ℝ z e) + (deriv F z * e).re := by
    intro z hz
    have hev : u =ᶠ[𝓝 z] fun z => (c / 4) * q z + (F z).re := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hu' w hw
    have h1 : HasFDerivAt q ((2 : ℝ) • innerSL ℝ z) z := by
      have := ((cq z).differentiableAt (by simp)).hasFDerivAt
      rwa [hq, fderiv_sq] at this
    have h2 : HasFDerivAt (fun z => (F z).re) (Complex.reCLM.comp
        ((ContinuousLinearMap.toSpanSingleton ℂ (deriv F z)).restrictScalars ℝ)) z :=
      Complex.reCLM.hasFDerivAt.comp z
        ((hF z hz).differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
    rw [hev.fderiv_eq, ((h1.const_mul (c / 4)).fun_add h2).fderiv]
    simp [mul_comm]
  have hF' := hF.deriv
  have hF'' := hF'.deriv
  refine ⟨fun z => ((c / 2 * ‖e‖ ^ 2 : ℝ) : ℂ) + deriv (deriv F) z * e * e,
    analyticOnNhd_const.add ((hF''.mul analyticOnNhd_const).mul analyticOnNhd_const), ?_⟩
  intro z hz
  have hdd : DifferentiableAt ℝ (fderiv ℝ u) z :=
    ((cu z (hr hz)).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have e1 : hess u z e e = fderiv ℝ (fun w => fderiv ℝ u w e) z e := by
    have := ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt (x := fderiv ℝ u z)).comp z hdd.hasFDerivAt
    rw [show (fun w => fderiv ℝ u w e) = (ContinuousLinearMap.apply ℝ ℝ e) ∘ fderiv ℝ u from rfl,
      this.fderiv]
    rfl
  have hev : (fun w => fderiv ℝ u w e) =ᶠ[𝓝 z]
      fun z => (c / 4) * (2 * inner ℝ z e) + (deriv F z * e).re := by
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw using d1 w hw
  have h1 : HasFDerivAt (fun z : ℂ => inner ℝ z e) (innerSL ℝ e) z := by
    have := (innerSL ℝ e).hasFDerivAt (x := z)
    refine this.congr_of_eventuallyEq (.of_forall fun w => ?_)
    exact real_inner_comm _ _
  have h2 : HasFDerivAt (fun z => (deriv F z * e).re) (Complex.reCLM.comp
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv (deriv F) z * e)).restrictScalars ℝ)) z :=
    Complex.reCLM.hasFDerivAt.comp z
      (((hF' z hz).differentiableAt.hasDerivAt.mul_const e).hasFDerivAt.restrictScalars ℝ)
  rw [e1, hev.fderiv_eq, (((h1.const_mul 2).const_mul (c / 4)).fun_add h2).fderiv]
  have h3 : inner ℝ e e = ‖e‖ ^ 2 := real_inner_self_eq_norm_sq e
  change (c / 4) * (2 * inner ℝ e e) + (e * (deriv (deriv F) z * e)).re = _
  rw [h3, Complex.add_re, Complex.ofReal_re, mul_comm e]
  ring

/-- Strong minimum principle on a ball. -/
lemma strong_min {G : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hG : AnalyticOnNhd ℂ G (ball z₀ r))
    (h0 : ∀ z ∈ ball z₀ r, 0 ≤ (G z).re) {z₁ : ℂ} (h1 : z₁ ∈ ball z₀ r) (hz : (G z₁).re = 0) :
    ∀ z ∈ ball z₀ r, (G z).re = 0 := by
  rcases hG.is_constant_or_isOpen (convex_ball z₀ r).isPreconnected with ⟨w, hw⟩ | ho
  · intro z h; rw [hw z h, ← hw z₁ h1, hz]
  · exfalso
    have hopen := ho _ subset_rfl isOpen_ball
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hopen (G z₁) ⟨z₁, h1, rfl⟩
    obtain ⟨z, hz', he⟩ := hb (show G z₁ - ((ε / 2 : ℝ) : ℂ) ∈ ball (G z₁) ε by
      rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (by linarith)]
      linarith)
    have := h0 z hz'
    rw [he, Complex.sub_re, hz, Complex.ofReal_re] at this
    linarith

/-- A null vector of a positive semidefinite symmetric form is in its kernel. -/
lemma ker_iff {B : ℂ →ₗ[ℝ] (ℂ →L[ℝ] ℝ)} (hs : ∀ v w, B v w = B w v) (hp : ∀ e, 0 ≤ B e e) (e : ℂ) :
    e ∈ LinearMap.ker B ↔ B e e = 0 := by
  rw [LinearMap.mem_ker]
  refine ⟨fun h => by rw [h]; rfl, fun h => ?_⟩
  ext w
  have hq := hp w
  set b := B e w with hb
  have h1 := hp (e + (-b / (B w w + 1)) • w)
  simp only [map_add, map_smul, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    smul_eq_mul, h, hs w e, ← hb] at h1
  have hpos : 0 < B w w + 1 := by linarith
  have h2 : 0 + -b / (B w w + 1) * b + (-b / (B w w + 1)) * (b + -b / (B w w + 1) * B w w) =
      -(b ^ 2 * (B w w + 2)) / (B w w + 1) ^ 2 := by
    field_simp; ring
  have h3 : 0 ≤ -(b ^ 2 * (B w w + 2)) / (B w w + 1) ^ 2 := by
    rw [← h2]; linarith
  have h4 : 0 ≤ -(b ^ 2 * (B w w + 2)) := by
    by_contra hn
    exact absurd h3 (not_le.2 (div_neg_of_neg_of_pos (not_le.1 hn) (by positivity)))
  have h5 : b ^ 2 = 0 := by nlinarith [sq_nonneg b, mul_nonneg (sq_nonneg b) hq]
  simpa using h5

lemma ker_const {U : Set ℂ} {u : ℂ → ℝ} {c : ℝ} (hU : IsOpen U) (hpre : IsPreconnected U)
    (hu : ContDiffOn ℝ 2 u U) (hc : ∀ z ∈ U, Laplacian.laplacian u z = c)
    (hp : ∀ z ∈ U, ∀ e : ℂ, 0 ≤ hess u z e e) {z w : ℂ} (hz : z ∈ U) (hw : w ∈ U) :
    LinearMap.ker (hess u z) = LinearMap.ker (hess u w) := by
  have hs : ∀ z ∈ U, ∀ v w, hess u z v w = hess u z w v := fun z hz v w =>
    (hu.contDiffAt (hU.mem_nhds hz)).isSymmSndFDerivAt (by simp) v w
  ext e
  rw [ker_iff (hs z hz) (hp z hz), ker_iff (hs w hw) (hp w hw)]
  refine hpre.induction₂ (fun a b => hess u a e e = 0 ↔ hess u b e e = 0) ?_
    (fun _ _ _ _ _ _ h1 h2 => h1.trans h2) (fun _ _ _ _ h => h.symm) hz hw
  intro a ha
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU a ha
  obtain ⟨G, hG, hGu⟩ := second_re hU hu hc hrU e
  have hG0 : ∀ z ∈ ball a r, 0 ≤ (G z).re := fun z hz => by rw [← hGu z hz]; exact hp z (hrU hz) e
  have haa := mem_ball_self (x := a) hr
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds haa)] with b hb
  rw [hGu a haa, hGu b hb]
  exact ⟨fun h => strong_min hG hG0 haa h b hb, fun h => strong_min hG hG0 hb h a haa⟩

lemma inv_convex {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (h0 : ∀ t, 0 < f t) :
    (∀ t, f t * deriv (deriv f) t ≤ 2 * (deriv f t) ^ 2) ↔ ConvexOn ℝ univ (fun t => (f t)⁻¹) := by
  have d1 : ∀ t, HasDerivAt f (deriv f t) t := fun t =>
    (hf.differentiable (by simp) t).hasDerivAt
  have hf' : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) f by rw [one_add_one_eq_two]; exact hf)).2.2
  have d2 : ∀ t, HasDerivAt (deriv f) (deriv (deriv f) t) t := fun t =>
    (hf'.differentiable (by simp) t).hasDerivAt
  have g1 : ∀ t, HasDerivAt (fun t => (f t)⁻¹) (-deriv f t / f t ^ 2) t := fun t =>
    (d1 t).inv (h0 t).ne'
  have e1 : deriv (fun t => (f t)⁻¹) = fun t => -deriv f t / f t ^ 2 := funext fun t => (g1 t).deriv
  have g2 : ∀ t, HasDerivAt (deriv fun t => (f t)⁻¹)
      ((2 * (deriv f t) ^ 2 - f t * deriv (deriv f) t) / f t ^ 3) t := fun t => by
    rw [e1]
    have hn := (h0 t).ne'
    refine ((d2 t).neg.div ((d1 t).pow 2) (pow_ne_zero 2 hn)).congr_deriv ?_
    simp only [Pi.neg_apply, Pi.pow_apply]
    field_simp; ring
  constructor
  · intro h
    refine convexOn_univ_of_deriv2_nonneg (fun t => (g1 t).differentiableAt)
      (fun t => (g2 t).differentiableAt) fun t => ?_
    rw [Function.iterate_succ, Function.iterate_one, Function.comp_apply, (g2 t).deriv]
    exact div_nonneg (by linarith [h t]) (pow_pos (h0 t) 3).le
  · intro h t
    have hm := h.monotoneOn_deriv fun t _ => (g1 t).differentiableAt
    have := (monotoneOn_univ.1 hm).deriv_nonneg (x := t)
    rw [(g2 t).deriv] at this
    have h3 := mul_nonneg this (pow_pos (h0 t) 3).le
    rw [div_mul_cancel₀ _ (pow_pos (h0 t) 3).ne'] at h3
    linarith

end MO402483c2

open OMA.S_mo_402483_c2 MO402483c2 in
theorem OMA.solution : type_of% @OMA.S_mo_402483_c2.main := by
  refine ⟨fun U u c hU hpre hu hc hp z hz w hw => ?_, fun f hf h0 => inv_convex hf h0⟩
  have hk := ker_const hU hpre hu hc hp hz hw
  refine ⟨hk, ?_⟩
  have h1 := LinearMap.rank_range_add_rank_ker (hess u z)
  have h2 := LinearMap.rank_range_add_rank_ker (hess u w)
  rw [hk, ← h2] at h1
  exact Cardinal.eq_of_add_eq_add_right h1 (Module.rank_lt_aleph0 ℝ _)
