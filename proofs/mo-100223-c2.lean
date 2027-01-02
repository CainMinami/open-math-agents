import OMAStatements.S_mo_100223_c2
import Mathlib

/-!
Part 1: by uniform boundedness and the closed graph theorem, differentiation would be a bounded operator for such a norm,
but `sin (2 π n t)` is an eigenvector of its square with eigenvalue `-(2 π n)^2`. Part 2: the evaluation bound comes from
integrating the derivative of `f ^ 2` over one period.
-/

namespace Loop100223

open Filter Topology OMA.S_mo_100223_c2
open scoped ContDiff

/-- In a Banach space of bounded functions with continuous evaluations, differentiation has bounded spectrum. -/
lemma no_banach {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (ev : ℝ → E →L[ℝ] ℝ) (hsep : ∀ f g, (∀ t, ev t f = ev t g) → f = g) (D : E →ₗ[ℝ] E)
    (hD : ∀ f t, HasDerivAt (fun s => ev s f) (ev t (D f)) t) (hbdd : ∀ f, ∃ C, ∀ t, ‖ev t f‖ ≤ C)
    (e : ℕ → E) (he : ∀ n, e n ≠ 0) (μ : ℕ → ℝ)
    (hμ : ∀ n : ℕ, (n : ℝ) ≤ μ n) (hDe : ∀ n : ℕ, D (D (e n)) = (-μ n) • e n) : False := by
  obtain ⟨C, hC⟩ := banach_steinhaus hbdd
  have hcont : Continuous D := by
    refine D.continuous_of_seq_closed_graph fun u x y hu hy => ?_
    apply hsep
    intro t
    have hunif : TendstoUniformly (fun n t => ev t (D (u n))) (fun t => ev t y) atTop := by
      rw [Metric.tendstoUniformly_iff]
      intro ε hε
      have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
      have h1 := Metric.tendsto_atTop.mp hy (ε / (C + 1)) (by positivity)
      obtain ⟨K, hK⟩ := h1
      filter_upwards [eventually_ge_atTop K] with n hn s
      have h2 := hK n hn
      rw [dist_comm, dist_eq_norm, ← map_sub]
      rw [dist_eq_norm] at h2
      calc ‖ev s (D (u n) - y)‖ ≤ ‖ev s‖ * ‖D (u n) - y‖ := (ev s).le_opNorm _
        _ ≤ C * ‖D (u n) - y‖ := mul_le_mul_of_nonneg_right (hC s) (norm_nonneg _)
        _ ≤ (C + 1) * ‖D (u n) - y‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
        _ < (C + 1) * (ε / (C + 1)) := mul_lt_mul_of_pos_left h2 (by positivity)
        _ = ε := by field_simp
    have h3 := hasDerivAt_of_tendstoUniformly hunif (Eventually.of_forall fun n x => hD (u n) x)
      (fun s => ((ev s).continuous.tendsto x).comp hu) t
    exact h3.unique (hD x t)
  let D' : E →L[ℝ] E := ⟨D, hcont⟩
  have hb : ∀ n : ℕ, μ n ≤ ‖D'‖ * ‖D'‖ := by
    intro n
    have h1 : ‖D' (D' (e n))‖ ≤ ‖D'‖ * (‖D'‖ * ‖e n‖) :=
      (D'.le_opNorm _).trans (mul_le_mul_of_nonneg_left (D'.le_opNorm _) (norm_nonneg _))
    have h2 : D' (D' (e n)) = (-μ n) • e n := hDe n
    rw [h2, norm_smul, ← mul_assoc, Real.norm_eq_abs, abs_neg, abs_of_nonneg ((Nat.cast_nonneg n).trans (hμ n))] at h1
    exact le_of_mul_le_mul_right h1 (norm_pos_iff.mpr (he n))
  obtain ⟨n, hn⟩ := exists_nat_gt (‖D'‖ * ‖D'‖)
  exact absurd ((hμ n).trans (hb n)) (not_le.mpr hn)

/-- The same statement for a seminorm on a bare vector space. -/
lemma no_seminorm {E : Type} [AddCommGroup E] [Module ℝ E] (N : Seminorm ℝ E) (h0 : ∀ f, N f = 0 → f = 0)
    (hc : SeqComplete N) (ev : ℝ → E →ₗ[ℝ] ℝ) (hev : ∀ t, ∃ C : ℝ, ∀ f, |ev t f| ≤ C * N f)
    (hsep : ∀ f g, (∀ t, ev t f = ev t g) → f = g) (D : E →ₗ[ℝ] E)
    (hD : ∀ f t, HasDerivAt (fun s => ev s f) (ev t (D f)) t) (hbdd : ∀ f, ∃ C, ∀ t, |ev t f| ≤ C)
    (e : ℕ → E) (he : ∀ n, e n ≠ 0) (μ : ℕ → ℝ)
    (hμ : ∀ n : ℕ, (n : ℝ) ≤ μ n) (hDe : ∀ n : ℕ, D (D (e n)) = (-μ n) • e n) : False := by
  let p : AddGroupNorm E :=
    { toFun := N
      map_zero' := map_zero N
      add_le' := map_add_le_add N
      neg' := map_neg_eq_map N
      eq_zero_of_map_eq_zero' := h0 }
  let : NormedAddCommGroup E := AddGroupNorm.toNormedAddCommGroup p
  have hnorm : ∀ x : E, ‖x‖ = N x := fun _ => rfl
  let : NormedSpace ℝ E := { norm_smul_le := fun a x => (map_smul_eq_mul N a x).le }
  have : CompleteSpace E := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨f, hf⟩ := hc u (fun ε hε => by
      obtain ⟨K, hK⟩ := hu ε hε
      exact ⟨K, fun i hi j hj => by simpa [dist_eq_norm, hnorm] using hK i hi j hj⟩)
    refine ⟨f, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    obtain ⟨K, hK⟩ := hf ε hε
    exact ⟨K, fun i hi => by simpa [dist_eq_norm, hnorm] using hK i hi⟩
  choose C hC using hev
  exact no_banach (fun t => (ev t).mkContinuous (C t) (fun f => hC t f)) hsep D hD hbdd e he μ hμ hDe

/-- Differentiation on smooth periodic functions. -/
noncomputable def derivV : V →ₗ[ℝ] V where
  toFun f := ⟨deriv f.1, (contDiff_infty_iff_deriv.mp f.2.1).2, fun x => by
    rw [← deriv_comp_add_const]
    congr 1
    funext y
    exact f.2.2 y⟩
  map_add' f g := by
    ext x
    exact deriv_add ((f.2.1.differentiable (by simp)) x) ((g.2.1.differentiable (by simp)) x)
  map_smul' c f := by
    ext x
    exact deriv_const_smul c ((f.2.1.differentiable (by simp)) x)

lemma hasDeriv (f : V) (t : ℝ) : HasDerivAt f.1 (deriv f.1 t) t :=
  ((f.2.1.differentiable (by simp)) t).hasDerivAt

lemma cont (f : V) : Continuous f.1 := f.2.1.continuous
lemma cont' (f : V) : Continuous (deriv f.1) := (derivV f).2.1.continuous

/-- A multiple of `sin (2 π (n + 1) t)`. -/
noncomputable def sinV (n : ℕ) : V :=
  ⟨fun t => Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t),
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id), fun t => by
      have h := Real.sin_add_nat_mul_two_pi (2 * Real.pi * ((n : ℝ) + 1) * t) (n + 1)
      change Real.sin (2 * Real.pi * ((n : ℝ) + 1) * (t + 1)) = Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t)
      rw [← h]
      congr 1
      push_cast
      ring⟩

lemma sinV_ne (n : ℕ) : sinV n ≠ 0 := by
  intro h
  have h1 := congrFun (congrArg Subtype.val h) (1 / (4 * ((n : ℝ) + 1)))
  have h2 : Real.sin (2 * Real.pi * ((n : ℝ) + 1) * (1 / (4 * ((n : ℝ) + 1)))) = 0 := h1
  have h3 : 2 * Real.pi * ((n : ℝ) + 1) * (1 / (4 * ((n : ℝ) + 1))) = Real.pi / 2 := by
    have : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  rw [h3, Real.sin_pi_div_two] at h2
  exact one_ne_zero h2

lemma sinV_deriv2 (n : ℕ) : derivV (derivV (sinV n)) = (-(2 * Real.pi * ((n : ℝ) + 1)) ^ 2) • sinV n := by
  ext t
  have h1 : deriv (fun t : ℝ => Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t)) =
      fun t => 2 * Real.pi * ((n : ℝ) + 1) * Real.cos (2 * Real.pi * ((n : ℝ) + 1) * t) := by
    funext s
    have := ((hasDerivAt_id s).const_mul (2 * Real.pi * ((n : ℝ) + 1))).sin
    simpa only [id, mul_one, one_mul, mul_comm] using this.deriv
  change deriv (deriv (fun t : ℝ => Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t))) t =
    (-(2 * Real.pi * ((n : ℝ) + 1)) ^ 2) * Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t)
  rw [h1]
  have := (((hasDerivAt_id t).const_mul (2 * Real.pi * ((n : ℝ) + 1))).cos).const_mul (2 * Real.pi * ((n : ℝ) + 1))
  have h2 := this.deriv
  simp only [id, mul_one] at h2
  rw [h2]
  ring

/-- The integrand of the Sobolev form. -/
noncomputable def integrand (f g : V) (t : ℝ) : ℝ := f.1 t * g.1 t + deriv f.1 t * deriv g.1 t

lemma integrand_cont (f g : V) : Continuous (integrand f g) :=
  ((cont f).mul (cont g)).add ((cont' f).mul (cont' g))

lemma integrand_nonneg (f : V) (t : ℝ) : 0 ≤ integrand f f t :=
  add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

lemma eval_bound (f : V) (t : ℝ) : f.1 t ^ 2 ≤ 2 * ∫ s in (0 : ℝ)..1, integrand f f s := by
  have hper : Function.Periodic (integrand f f) 1 := by
    intro x
    have h1 := f.2.2 x
    have h2 := (derivV f).2.2 x
    change deriv f.1 (x + 1) = deriv f.1 x at h2
    simp only [integrand, h1, h2]
  have hshift : ∫ s in (t - 1)..t, integrand f f s = ∫ s in (0 : ℝ)..1, integrand f f s := by
    have := hper.intervalIntegral_add_eq (t - 1) 0
    simpa using this
  have hI : ∀ a b, IntervalIntegrable (integrand f f) MeasureTheory.volume a b :=
    fun a b => (integrand_cont f f).intervalIntegrable a b
  have hpt : ∀ s ∈ Set.Icc (t - 1) t,
      f.1 t ^ 2 - (∫ x in (t - 1)..t, integrand f f x) ≤ integrand f f s := by
    intro s hs
    have hFTC : ∫ x in s..t, 2 * f.1 x * deriv f.1 x = f.1 t ^ 2 - f.1 s ^ 2 := by
      rw [sq, sq]
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x => f.1 x * f.1 x) (fun x _ => ?_)
        (((continuous_const.mul (cont f)).mul (cont' f)).intervalIntegrable _ _)
      have h := (hasDeriv f x).mul (hasDeriv f x)
      exact h.congr_deriv (by ring)
    have h1 : ∫ x in s..t, 2 * f.1 x * deriv f.1 x ≤ ∫ x in s..t, integrand f f x := by
      refine intervalIntegral.integral_mono_on hs.2
        (((continuous_const.mul (cont f)).mul (cont' f)).intervalIntegrable _ _) (hI _ _) fun x _ => ?_
      simp only [integrand]
      nlinarith [sq_nonneg (f.1 x - deriv f.1 x)]
    have h2 : ∫ x in s..t, integrand f f x ≤ ∫ x in (t - 1)..t, integrand f f x :=
      intervalIntegral.integral_mono_interval hs.1 hs.2 le_rfl
        (Eventually.of_forall fun x => integrand_nonneg f x) (hI _ _)
    have h3 : f.1 s ^ 2 ≤ integrand f f s := by
      simp only [integrand]; nlinarith [mul_self_nonneg (deriv f.1 s)]
    linarith
  have hint := intervalIntegral.integral_mono_on (by linarith : t - 1 ≤ t)
    (continuous_const.intervalIntegrable _ _) (hI _ _) hpt
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_sub_cancel, one_mul, hshift] at hint
  linarith

/-- The Sobolev inner product. -/
noncomputable def sobolev : InnerProductSpace.Core ℝ V where
  inner f g := ∫ t in (0 : ℝ)..1, integrand f g t
  conj_inner_symm f g := by
    simp only [conj_trivial]
    exact intervalIntegral.integral_congr fun t _ => by simp only [integrand]; ring
  re_inner_nonneg f := by
    exact intervalIntegral.integral_nonneg zero_le_one fun t _ => integrand_nonneg f t
  add_left f g h := by
    rw [← intervalIntegral.integral_add ((integrand_cont f h).intervalIntegrable _ _)
      ((integrand_cont g h).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have h1 : deriv (f + g).1 t = deriv f.1 t + deriv g.1 t := congrFun (congrArg Subtype.val (derivV.map_add f g)) t
    have h2 : (f + g).1 t = f.1 t + g.1 t := rfl
    simp only [integrand, h1, h2]; ring
  smul_left f g r := by
    simp only [conj_trivial]
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have h1 : deriv (r • f).1 t = r * deriv f.1 t := congrFun (congrArg Subtype.val (derivV.map_smul r f)) t
    have h2 : (r • f).1 t = r * f.1 t := rfl
    simp only [integrand, h1, h2]; ring
  definite f hf := by
    ext t
    have h := eval_bound f t
    have hf' : ∫ s in (0 : ℝ)..1, integrand f f s = 0 := hf
    rw [hf', mul_zero] at h
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (le_antisymm h (sq_nonneg _))

end Loop100223

open Loop100223 OMA.S_mo_100223_c2 in
theorem OMA.solution : type_of% @OMA.S_mo_100223_c2.main := by
  refine ⟨?_, sobolev, fun f g => rfl, fun f t => eval_bound f t⟩
  rintro ⟨N, h0, hc, hev⟩
  let ev : ℝ → V →ₗ[ℝ] ℝ := fun t => (LinearMap.proj t).comp V.subtype
  refine no_seminorm N h0 hc ev hev (fun f g h => Subtype.ext (funext h)) derivV (fun f t => hasDeriv f t) ?_ sinV sinV_ne
    (fun n => (2 * Real.pi * ((n : ℝ) + 1)) ^ 2) (fun n => ?_) sinV_deriv2
  · intro f
    obtain ⟨C, hC⟩ := (f.2.2.isBounded_of_continuous one_ne_zero (cont f)).exists_norm_le
    exact ⟨C, fun t => hC _ ⟨t, rfl⟩⟩
  · have h1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h2 := Real.pi_gt_three
    have h3 : (n : ℝ) + 1 ≤ 2 * Real.pi * ((n : ℝ) + 1) := by nlinarith
    nlinarith
