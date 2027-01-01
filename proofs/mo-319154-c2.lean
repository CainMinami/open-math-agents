import OMAStatements.S_mo_319154_c2

open MeasureTheory InnerProductSpace Laplacian OMA.S_mo_319154_c2
open scoped ContDiff Topology

private lemma density_regular {v : ℂ → ℝ} (hv : ContDiff ℝ ∞ v)
    (hc : HasCompactSupport v) :
    Continuous (density v) ∧ HasCompactSupport (density v) := by
  refine ⟨(hv.continuous_fderiv (by simp)).norm.pow 2, ?_⟩
  exact (hc.fderiv ℝ).norm.comp_left (g := fun t : ℝ => t ^ 2) (by simp)

private lemma density_scale {v : ℂ → ℝ} (hv : ContDiff ℝ ∞ v) (a : ℝ) :
    density (a • v) = fun x => a ^ 2 * density v x := by
  funext x
  unfold density
  rw [fderiv_const_smul (hv.differentiable (by simp) x), norm_smul,
    mul_pow, Real.norm_eq_abs, sq_abs]

private lemma fourth (v : ℂ → ℝ) : powerAbs 4 v = v * v := by
  funext x
  unfold powerAbs
  rw [show (4 : ℝ) / 2 = ↑(2 : ℕ) by norm_num, Real.rpow_natCast, sq_abs, sq]
  rfl

set_option maxHeartbeats 800000 in
private lemma test_profile :
    ∃ u : ℂ → ℝ, ContDiff ℝ ∞ u ∧ HasCompactSupport u ∧
      ContDiff ℝ ∞ (-(Δ u)) ∧ HasCompactSupport (-(Δ u)) ∧
      0 < ∫ x, density (-(Δ u)) x := by
  let b : ContDiffBump (0 : ℂ) := ⟨1, 2, by norm_num, by norm_num⟩
  let u : ℂ → ℝ := b
  have hu : ContDiff ℝ ∞ u := b.contDiff
  have hc : HasCompactSupport u := b.hasCompactSupport
  let f := hc.toSchwartzMap hu
  let g : SchwartzMap ℂ ℝ := Δ f
  have he : (⇑g : ℂ → ℝ) = Δ u := funext (SchwartzMap.laplacian_apply f)
  have hs : ContDiff ℝ ∞ (-(Δ u)) := by
    rw [← he]
    exact g.smooth'.neg
  have hk : HasCompactSupport (-(Δ u)) := by
    rw [laplacian_eq_iteratedFDeriv_complexPlane]
    apply HasCompactSupport.neg
    have haux := (hc.iteratedFDeriv (𝕜 := ℝ) 2).comp_left
      (g := fun T : (ℂ [×2]→L[ℝ] ℝ) => T ![1, 1] + T ![Complex.I, Complex.I]) (by simp)
    exact haux
  refine ⟨u, hu, hc, hs, hk, ?_⟩
  -- A flat neighborhood at the center forces a constant Laplacian to vanish.
  have hz : Δ u 0 = 0 := by
    have h : u =ᶠ[𝓝 0] (fun _ => (1 : ℝ)) := b.eventuallyEq_one
    rw [(laplacian_congr_nhds h).eq_of_nhds, laplacian_const]
    rfl
  have hn : ∃ x, fderiv ℝ (-(Δ u)) x ≠ 0 := by
    by_contra! h
    have hzero : Δ u = 0 := by
      funext x
      have e := is_const_of_fderiv_eq_zero (hs.differentiable (by simp)) h x 0
      simpa [hz] using e
    have hh : HarmonicOnNhd u Set.univ := by
      intro x _
      refine ⟨(hu.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt, ?_⟩
      rw [hzero]
    have eq := bounded_harmonic_on_complex_plane_is_constant u hh
      (hc.isCompact_range hu.continuous).isBounded 0 3
    have h0 : u 0 = 1 := b.eventuallyEq_one.eq_of_nhds
    have h3 : u 3 = 0 := b.zero_of_le_dist (by
      change (2 : ℝ) ≤ dist (3 : ℂ) 0
      norm_num)
    exact one_ne_zero (h0.symm.trans (eq.trans h3))
  obtain ⟨x, hx⟩ := hn
  obtain ⟨hcont, hcomp⟩ := density_regular hs hk
  exact hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hcomp
    (fun y => sq_nonneg _) (x := x) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_319154_c2.main) := by
  intro H
  obtain ⟨C, _, hC⟩ := H 2 4 (by norm_num) (by norm_num)
  obtain ⟨u, hu, hc, hv, hk, hB⟩ := test_profile
  let v := -(Δ u)
  let B := ∫ x, density v x
  let A := ∫ x, density (v * v) x
  change 0 < B at hB
  let a := Real.sqrt (B / (|C * A| + 1))
  have ha : 0 < a := Real.sqrt_pos.2 (by positivity)
  have he : a ^ 2 * (|C * A| + 1) = B := by
    rw [show a ^ 2 = B / (|C * A| + 1) from Real.sq_sqrt (by positivity)]
    exact div_mul_cancel₀ _ (by positivity)
  have hlt : a ^ 2 * (C * A) < B := by
    exact (mul_lt_mul_of_pos_left (lt_add_of_le_of_pos (le_abs_self _) zero_lt_one)
      (sq_pos_of_pos ha)).trans_eq he
  have hLambda : lambdaS 2 (a • u) = a • v := by
    simp only [lambdaS, if_true]
    funext x
    rw [Pi.neg_apply, laplacian_smul a (hu.of_le (by decide : (2 : WithTop ℕ∞) ≤ ∞)).contDiffAt]
    simp [v]
  have hp : powerAbs 4 (a • v) = (a ^ 2) • (v * v) := by
    rw [fourth]
    funext x
    simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hcu : HasCompactSupport (a • u) :=
    hc.comp_left (g := fun t => a * t) (by simp)
  have h := hC (a • u) (hu.const_smul a) hcu
  have hvv : ContDiff ℝ ∞ (v * v) := hv.mul hv
  rw [hLambda, hp, density_scale hv, density_scale hvv] at h
  obtain ⟨c₁, k₁⟩ := density_regular hv hk
  obtain ⟨c₂, k₂⟩ := density_regular hvv (hk.mul_right (f' := v))
  specialize h ((c₁.integrable_of_hasCompactSupport k₁).const_mul _)
    ((c₂.integrable_of_hasCompactSupport k₂).const_mul _)
  rw [integral_const_mul, integral_const_mul] at h
  change a ^ 2 * B ≤ C * ((a ^ 2) ^ 2 * A) at h
  apply (not_lt_of_ge h)
  calc
    _ = a ^ 2 * (a ^ 2 * (C * A)) := by ring
    _ < _ := mul_lt_mul_of_pos_left hlt (sq_pos_of_pos ha)
