import OMAReductions.R_opg_slice_ribbon_problem_0_R3

-- Credit: @Qwert-ly

/-!
# Smooth radial extension of a sphere isotopy

Use the radius to choose the isotopy time, keeping the extension equal to the
identity near the origin. Since the extension preserves radius, the inverse
isotopy uses the same time on each sphere. Differentiating the inverse identity
gives a left inverse for the derivative.
-/

open OMA.S_opg_slice_ribbon_problem_0
open scoped ContDiff

private noncomputable def radialTime (r : ℝ) : ℝ :=
  Real.smoothTransition (3 * r - 1)

private lemma radialTime_mem (r : ℝ) : radialTime r ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma radialTime_zero {r : ℝ} (hr : r ≤ 1 / 3) : radialTime r = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  linarith

private lemma radialTime_one {r : ℝ} (hr : 2 / 3 ≤ r) : radialTime r = 1 := by
  apply Real.smoothTransition.one_of_one_le
  linarith

private lemma radialTime_smooth : ContDiff ℝ ∞ radialTime := by
  have h : ContDiff ℝ ∞ (fun r : ℝ => 3 * r - 1) :=
    (contDiff_const.mul contDiff_id).sub contDiff_const
  exact Real.smoothTransition.contDiff.comp h

private noncomputable def radialExtension (A : ℝ → Euclidean 4 → Euclidean 4)
    (y : Euclidean 4) : Euclidean 4 :=
  ‖y‖ • A (radialTime ‖y‖) (NormedSpace.normalize y)

private lemma radialExtension_zero (A : ℝ → Euclidean 4 → Euclidean 4) :
    radialExtension A 0 = 0 := by
  simp [radialExtension]

private lemma radialExtension_smooth {A : ℝ → Euclidean 4 → Euclidean 4}
    (hA : ContDiff ℝ ∞ (Function.uncurry A)) (h₀ : ∀ y, ‖y‖ = 1 → A 0 y = y) :
    ContDiff ℝ ∞ (radialExtension A) := by
  apply contDiff_iff_contDiffAt.mpr
  intro y
  by_cases hy : y = 0
  · subst y
    apply contDiffAt_id.congr_of_eventuallyEq
    filter_upwards [Metric.ball_mem_nhds (0 : Euclidean 4) (show (0 : ℝ) < 1 / 3 by norm_num)]
      with z hz
    change radialExtension A z = z
    by_cases hz₀ : z = 0
    · subst z
      exact radialExtension_zero A
    have hz' : ‖z‖ < 1 / 3 := by simpa only [Metric.mem_ball, dist_zero_right] using hz
    rw [radialExtension, radialTime_zero hz'.le, h₀ _ (NormedSpace.norm_normalize hz₀),
      NormedSpace.norm_smul_normalize]
  · have hr : ContDiffAt ℝ ∞ (fun z : Euclidean 4 => ‖z‖) y := contDiffAt_norm ℝ hy
    have hu : ContDiffAt ℝ ∞ (NormedSpace.normalize : Euclidean 4 → Euclidean 4) y :=
      (hr.inv (norm_ne_zero_iff.mpr hy)).smul contDiffAt_id
    have ht := radialTime_smooth.comp_contDiffAt y hr
    exact hr.smul (hA.comp_contDiffAt y (ht.prodMk hu))

private lemma radialExtension_spec (A B : ℝ → Euclidean 4 → Euclidean 4)
    (h : ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ y, ‖y‖ = 1 → ‖A s y‖ = 1 ∧ B s (A s y) = y) :
    (∀ y, ‖radialExtension A y‖ = ‖y‖) ∧
      Function.LeftInverse (radialExtension B) (radialExtension A) := by
  have hs (y : Euclidean 4) (hy : y ≠ 0) :=
    h _ (radialTime_mem ‖y‖) _ (NormedSpace.norm_normalize hy)
  have hn (y : Euclidean 4) : ‖radialExtension A y‖ = ‖y‖ := by
    by_cases hy : y = 0
    · rw [hy, radialExtension_zero]
    rw [radialExtension, norm_smul_of_nonneg (norm_nonneg y), (hs y hy).1, mul_one]
  refine ⟨hn, ?_⟩
  intro y
  by_cases hy : y = 0
  · rw [hy, radialExtension_zero, radialExtension_zero]
  have hu : NormedSpace.normalize (radialExtension A y) =
      A (radialTime ‖y‖) (NormedSpace.normalize y) := by
    rw [radialExtension, NormedSpace.normalize_smul_of_pos (norm_pos_iff.mpr hy),
      NormedSpace.normalize_eq_self_of_norm_eq_one (hs y hy).1]
  rw [radialExtension, hn y, hu, (hs y hy).2, NormedSpace.norm_smul_normalize]

theorem OMA.solution : OMA.R_opg_slice_ribbon_problem_0_R3.H3 := by
  intro A B hA hB h₀ hiso
  have hB₀ (y : Euclidean 4) (hy : ‖y‖ = 1) : B 0 y = y := by
    have h := (hiso 0 ⟨le_rfl, zero_le_one⟩ y hy).2.2.1
    rwa [h₀ y hy] at h
  have hF := radialExtension_smooth hA h₀
  have hG := radialExtension_smooth hB hB₀
  obtain ⟨hn, hL⟩ := radialExtension_spec A B fun s hs y hy =>
    ⟨(hiso s hs y hy).1, (hiso s hs y hy).2.2.1⟩
  obtain ⟨_, hR⟩ := radialExtension_spec B A fun s hs y hy =>
    ⟨(hiso s hs y hy).2.1, (hiso s hs y hy).2.2.2⟩
  have hbij : Function.Bijective (radialExtension A) :=
    Function.bijective_iff_has_inverse.mpr ⟨radialExtension B, hL, hR⟩
  refine ⟨radialExtension A, hF, hbij.injective, ?_, hn, ?_⟩
  · intro y
    have hc := fderiv_comp y (hG.differentiable (by simp) (radialExtension A y))
      (hF.differentiable (by simp) y)
    rw [hL.comp_eq_id, fderiv_id] at hc
    have hi : Function.LeftInverse (fderiv ℝ (radialExtension B) (radialExtension A y))
        (fderiv ℝ (radialExtension A) y) := by
      intro v
      exact DFunLike.congr_fun hc.symm v
    exact hi.injective
  · intro y hy
    rw [radialExtension, hy, radialTime_one (by norm_num : (2 : ℝ) / 3 ≤ 1),
      NormedSpace.normalize_eq_self_of_norm_eq_one hy, one_smul]
