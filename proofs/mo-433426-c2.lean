import OMAStatements.S_mo_433426_c2
import Mathlib

namespace K433426
open OMA.S_mo_433426_c2 Filter Topology

lemma one (V f : ℝ → ℝ) (w : ℝ) (u : ℝ → ℂ) (hV : Differentiable ℝ V) (hm : StrictMono V)
    (hb : ∃ C, ∀ x, |V x| ≤ C) (hf : Continuous f) (h : IsStanding V f w u) : u = 0 := by
  obtain ⟨hu, hu', heq, t1, t2, t3, t4⟩ := h
  obtain ⟨C, hC⟩ := hb
  set F : ℝ → ℝ := fun s => ∫ r in (0 : ℝ)..s, f r with hF
  have hFd : ∀ s, HasDerivAt F (f s) s := fun s => hf.deriv_integral f 0 s ▸
    (intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      hf.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuousAt).differentiableAt.hasDerivAt
  set E : ℝ → ℝ := fun x => -‖deriv u x‖ ^ 2 + (V x - w) * ‖u x‖ ^ 2 + F (‖u x‖ ^ 2) with hE
  have hE' : ∀ x, HasDerivAt E (deriv V x * ‖u x‖ ^ 2) x := by
    intro x
    have a1 := (hu x).hasDerivAt.norm_sq
    have a2 := (hu' x).hasDerivAt.norm_sq
    have a3 := ((hV x).hasDerivAt.sub_const w).mul a1
    have a4 := (hFd (‖u x‖ ^ 2)).comp x a1
    have a5 := (a2.neg.add a3).add a4
    have e : deriv (deriv u) x = (V x - w + f (‖u x‖ ^ 2)) • u x := by
      rw [Complex.real_smul]; push_cast; linear_combination (-1 : ℂ) * heq x
    refine a5.congr_deriv ?_
    rw [e, inner_smul_right, real_inner_comm (u x) (deriv u x)]
    ring
  have hdV : ∀ x, 0 ≤ deriv V x := fun x => hm.monotone.deriv_nonneg
  have hmono : Monotone E := monotone_of_deriv_nonneg (fun x => (hE' x).differentiableAt)
    fun x => by rw [(hE' x).deriv]; exact mul_nonneg (hdV x) (by positivity)
  have lim : ∀ l : Filter ℝ, Tendsto u l (𝓝 0) → Tendsto (deriv u) l (𝓝 0) → Tendsto E l (𝓝 0) := by
    intro l h1 h2
    have b1 : Tendsto (fun x => ‖u x‖ ^ 2) l (𝓝 0) := by simpa using h1.norm.pow 2
    have b2 : Tendsto (fun x => ‖deriv u x‖ ^ 2) l (𝓝 0) := by simpa using h2.norm.pow 2
    have b3 : Tendsto (fun x => F (‖u x‖ ^ 2)) l (𝓝 0) := by
      have := (hFd 0).continuousAt.tendsto.comp b1
      simpa [hF, Function.comp_def] using this
    have b4 : Tendsto (fun x => (V x - w) * ‖u x‖ ^ 2) l (𝓝 0) := by
      refine squeeze_zero_norm (a := fun x => (C + |w|) * ‖u x‖ ^ 2) (fun x => ?_) (by simpa using b1.const_mul (C + |w|))
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ ‖u x‖ ^ 2)]
      gcongr
      exact (abs_sub _ _).trans (by linarith [hC x])
    simpa [hE] using (b2.neg.add b4).add b3
  have hE0 : ∀ x, E x = 0 := fun x => le_antisymm
    (hmono.ge_of_tendsto (lim _ t1 t3) x) (hmono.le_of_tendsto (lim _ t2 t4) x)
  have hz : ∀ x, deriv V x * ‖u x‖ ^ 2 = 0 := by
    intro x
    have : E = fun _ => 0 := funext hE0
    have h1 := hE' x
    rw [this] at h1
    exact h1.unique (hasDerivAt_const x 0)
  funext x
  by_contra hx
  have hx : u x ≠ 0 := hx
  have hn := hu.continuous.continuousAt.eventually_ne hx
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hn
  have hconst : V (x + δ / 2) = V x := by
    have hd : ∀ y ∈ Metric.ball x δ, deriv V y = 0 := fun y hy =>
      (mul_eq_zero.1 (hz y)).resolve_right (pow_ne_zero _ (norm_ne_zero_iff.2 (hball y hy)))
    refine (convex_ball x δ).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ) hV.differentiableOn
      (fun y hy => ?_) ?_ ?_
    · rw [fderivWithin_of_isOpen Metric.isOpen_ball hy]
      ext; simpa using hd y hy
    · rw [Metric.mem_ball, Real.dist_eq]; rw [add_sub_cancel_left, abs_of_pos (by positivity)]; linarith
    · exact Metric.mem_ball_self hδ
  exact absurd hconst (hm (by linarith)).ne'

lemma coshT : Tendsto Real.cosh atTop atTop :=
  tendsto_atTop_mono (fun x => by rw [Real.cosh_eq]; linarith [Real.exp_pos (-x)])
    (Real.tendsto_exp_atTop.atTop_div_const (by norm_num : (0 : ℝ) < 2))

lemma coshB : Tendsto Real.cosh atBot atTop := by
  have := coshT.comp tendsto_neg_atBot_atTop
  simpa [Function.comp_def] using this

lemma two (θ a k : ℝ) (hk : 0 < k) :
    IsStanding (fun _ => 0) (fun s => -s) (-k ^ 2) (soliton θ a k) ∧ ∀ x, soliton θ a k x ≠ 0 := by
  set c := Complex.exp (θ * Complex.I) with hc
  have hcn : ‖c‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hpos : ∀ y, 0 < Real.cosh y := Real.cosh_pos
  have hin : ∀ x, HasDerivAt (fun x => k * (x - a)) k x := fun x => by
    simpa using ((hasDerivAt_id x).sub_const a).const_mul k
  have d1 : ∀ x, HasDerivAt (fun x => Real.sqrt 2 * k / Real.cosh (k * (x - a)))
      (-(Real.sqrt 2 * k ^ 2 * Real.sinh (k * (x - a)) / Real.cosh (k * (x - a)) ^ 2)) x := fun x => by
    have := (hasDerivAt_const x (Real.sqrt 2 * k)).div (hin x).cosh (hpos _).ne'
    refine this.congr_deriv ?_
    have := (hpos (k * (x - a))).ne'
    field_simp; ring
  have d2 : ∀ x, HasDerivAt
      (fun x => -(Real.sqrt 2 * k ^ 2 * Real.sinh (k * (x - a)) / Real.cosh (k * (x - a)) ^ 2))
      (k ^ 2 * (Real.sqrt 2 * k / Real.cosh (k * (x - a))) - (Real.sqrt 2 * k / Real.cosh (k * (x - a))) ^ 3) x :=
    fun x => by
    have := (((hin x).sinh.const_mul (Real.sqrt 2 * k ^ 2)).div ((hin x).cosh.pow 2)
      (pow_ne_zero 2 (hpos _).ne')).neg
    refine this.congr_deriv ?_
    have h0 := (hpos (k * (x - a))).ne'
    have h1 := Real.cosh_sq (k * (x - a))
    have h3 : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by rw [pow_succ, hs2]
    have h4 : Real.sinh (k * (x - a)) ^ 2 = Real.cosh (k * (x - a)) ^ 2 - 1 := by linarith
    simp only [Pi.pow_apply]
    rw [div_pow, mul_pow (Real.sqrt 2) k 3, h3]
    generalize Real.cosh (k * (x - a)) = C at *
    generalize Real.sinh (k * (x - a)) = S at *
    norm_num
    field_simp
    linear_combination (2 : ℝ) * h4
  have D1 : deriv (soliton θ a k) = fun x =>
      c * ((-(Real.sqrt 2 * k ^ 2 * Real.sinh (k * (x - a)) / Real.cosh (k * (x - a)) ^ 2) : ℝ) : ℂ) :=
    funext fun x => ((d1 x).ofReal_comp.const_mul c).deriv
  have l1 : ∀ l : Filter ℝ, Tendsto (fun x => Real.cosh (k * (x - a))) l atTop →
      Tendsto (soliton θ a k) l (𝓝 0) ∧ Tendsto (deriv (soliton θ a k)) l (𝓝 0) := by
    intro l hl
    have hl' := hl.inv_tendsto_atTop
    constructor
    · refine squeeze_zero_norm (a := fun x => Real.sqrt 2 * k * (Real.cosh (k * (x - a)))⁻¹) (fun x => ?_)
        (by simpa using hl'.const_mul (Real.sqrt 2 * k))
      unfold soliton
      rw [norm_mul, ← hc, hcn, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (div_nonneg (by positivity) (hpos _).le), div_eq_mul_inv]
    · rw [D1]
      refine squeeze_zero_norm (a := fun x => Real.sqrt 2 * k ^ 2 * (Real.cosh (k * (x - a)))⁻¹) (fun x => ?_)
        (by simpa using hl'.const_mul (Real.sqrt 2 * k ^ 2))
      have hp := hpos (k * (x - a))
      have hsc : |Real.sinh (k * (x - a))| ≤ Real.cosh (k * (x - a)) := by
        rw [← Real.cosh_abs, Real.abs_sinh]; exact (Real.sinh_lt_cosh _).le
      rw [norm_mul, hcn, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_div, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ Real.sqrt 2 * k ^ 2), abs_of_nonneg (by positivity :
          0 ≤ Real.cosh (k * (x - a)) ^ 2), div_le_iff₀ (by positivity)]
      calc Real.sqrt 2 * k ^ 2 * |Real.sinh (k * (x - a))|
          ≤ Real.sqrt 2 * k ^ 2 * Real.cosh (k * (x - a)) := by gcongr
        _ = _ := by field_simp
  have T := l1 atTop (coshT.comp ((tendsto_atTop_add_const_right _ (-a) tendsto_id).const_mul_atTop hk))
  have B := l1 atBot (coshB.comp ((tendsto_atBot_add_const_right _ (-a) tendsto_id).const_mul_atBot hk))
  refine ⟨⟨fun x => ((d1 x).ofReal_comp.const_mul c).differentiableAt, ?_, ?_, T.1, B.1, T.2, B.2⟩, ?_⟩
  · rw [D1]; exact fun x => ((d2 x).ofReal_comp.const_mul c).differentiableAt
  · intro x
    rw [D1, ((d2 x).ofReal_comp.const_mul c).deriv]
    have hn : ‖soliton θ a k x‖ ^ 2 = (Real.sqrt 2 * k / Real.cosh (k * (x - a))) ^ 2 := by
      unfold soliton
      rw [norm_mul, ← hc, hcn, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [hn]
    unfold soliton
    rw [← hc]
    push_cast
    ring
  · intro x
    unfold soliton
    refine mul_ne_zero (Complex.exp_ne_zero _) ?_
    rw [Complex.ofReal_ne_zero]
    have := hpos (k * (x - a))
    positivity

end K433426

open K433426 in
theorem OMA.solution : type_of% @OMA.S_mo_433426_c2.main := by
  refine ⟨one, two, fun ε hε w u => ⟨fun h => ?_, ?_⟩⟩
  · refine one _ _ w u (Real.differentiable_arctan.const_mul ε) (Real.arctan_strictMono.const_mul hε)
      ⟨ε * (Real.pi / 2), fun x => ?_⟩ continuous_neg h
    rw [abs_mul, abs_of_pos hε]
    gcongr
    exact abs_le.2 ⟨(Real.neg_pi_div_two_lt_arctan x).le, (Real.arctan_lt_pi_div_two x).le⟩
  · rintro rfl
    have : deriv (0 : ℝ → ℂ) = 0 := by ext; simp
    refine ⟨differentiable_const _, by rw [this]; exact differentiable_const _, fun x => by rw [this, this]; simp, ?_⟩
    rw [this]
    exact ⟨tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩
